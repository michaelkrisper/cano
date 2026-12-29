// cano: a small console editor with the usual keys (^S ^C ^V ^Z ^F, mouse).
// One file, nothing but libc. build: make && make install   (see README.md)
//
// Text: one gap buffer holding the file's bytes. The line index is a gap array
// that shares the text gap's position: starts in front of the gap are stored as
// offsets from the beginning, starts behind it as distances from the end. Typing
// therefore changes neither half, and only moving the gap costs anything.
//
// Screen: each row is built in memory and sent only if its hash changed. A line that is
// too long takes several rows (^W). Where they break is worked out when needed, not stored.
//
// Menu: the table menus[], the first row of the screen (bar), the keys beside it. An entry is just the key it stands for.
//
// Colours: the 8 of the terminal for the text, greys and a few others for the rest. The greys are
// mirrored (grey()) if the terminal says that its background is bright (OSC 11).
//
// Map: the file in Braille at the right edge, a dot is a line and 4 columns. The cells
// are kept until one of their lines changes, scrolling only moves them.
//
// Clipboard: OSC 52 in both directions, so the terminal does the work. No helper
// process, and it also works under sudo and over ssh.
//
// Highlighting: a line scanner driven by the table langs[]. One state byte per
// line carries open comments and strings over; hv is the last line whose state
// is known, an edit just lowers it.
//
// Go to (^P, Shift twice): no index is kept. The files are read and searched in slices of a few
// ms while no key comes, so typing never waits for them. Go to definition (^O) searches the same
// way if the file itself does not have it, and so do usages (^U) and completion (^Space). There is no
// parser, the look of a line has to do.
#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <locale.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>                  // rename
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#include <wchar.h>
#ifdef __SSE2__
#include <emmintrin.h>
#endif

#define TABW 4
#define HLMAX (1u << 20)            // longer lines stay uncoloured
#define HLFILE (64u << 20)          // larger files stay uncoloured
#define MAXLEN 0xfff00000u          // offsets are 32 bit

typedef uint8_t u8;
typedef uint32_t u32;
typedef struct { char *p; size_t n, cap; } str;

static void rescue(void);

static void *grow(void *p, size_t n) {
    p = realloc(p, n);
    if (!p) { rescue(); _exit(1); }
    return p;
}

static void sadd(str *s, const void *p, size_t n) {
    if (!n) return;
    if (s->n + n > s->cap) { s->cap = (s->n + n) * 3 / 2 + 64; s->p = grow(s->p, s->cap); }
    char *d = s->p + s->n;
    s->n += n;
    if (n >= 8 && n <= 16) {        // most pieces are short, a call to memcpy() costs more than they do
        uint64_t a, b;
        memcpy(&a, p, 8);
        memcpy(&b, (const char *)p + n - 8, 8);
        memcpy(d, &a, 8);
        memcpy(d + n - 8, &b, 8);
    } else if (n < 8) for (size_t i = 0; i < n; i++) d[i] = ((const char *)p)[i];
    else memcpy(d, p, n);
}

static void sputs(str *s, const char *z) { sadd(s, z, strlen(z)); }

// The little of printf that is needed here: %s, %u and %*u.
static void vfmt(str *s, const char *f, va_list ap) {
    for (const char *e; *f; f = e) {
        e = strchrnul(f, '%');
        sadd(s, f, (size_t)(e - f));
        if (!*e) break;
        char t[16], *end = t + sizeof t, *p = end;
        u32 w = 0;
        if (*++e == '*') { w = va_arg(ap, u32); e++; }
        if (*e++ == 's') { sputs(s, va_arg(ap, const char *)); continue; }
        u32 v = va_arg(ap, u32);
        do *--p = (char)('0' + v % 10); while (v /= 10);
        while (p > t && end - p < (long)w) *--p = ' ';
        sadd(s, p, (size_t)(end - p));
    }
}

static void fmt(str *s, const char *f, ...) {
    va_list ap;
    va_start(ap, f);
    vfmt(s, f, ap);
    va_end(ap);
}

static int wall(int fd, const char *p, size_t n) {
    while (n) {
        ssize_t w = write(fd, p, n);
        if (w < 0 && errno == EAGAIN) { poll(&(struct pollfd){ fd, POLLOUT, 0 }, 1, -1); continue; }
        if (w < 0 && errno != EINTR) return -1;
        if (w > 0) { p += w; n -= (size_t)w; }
    }
    return 0;
}

// ---- text and line index ---------------------------------------------------

static char *buf;                   // text = [0,gs) + [ge,bcap)
static u32 bcap, gs, ge;
static u32 *lo;                     // line starts, see top
static u8 *ls;                      // highlighter state at each line start
static u32 lcap, lgs, lge, hv, hold;     // hold: the states behind hv up to here follow from one another
static u32 d0, d1 = UINT32_MAX;     // lines changed since the last draw
static u32 back[32], nback;         // where the jumps to a definition in this file came from

static u32 len(void) { return bcap - (ge - gs); }
static u32 nlines(void) { return lcap - (lge - lgs); }
static char at(u32 p) { return buf[p < gs ? p : p + (ge - gs)]; }
static u32 lstart(u32 l) { return l < lgs ? lo[l] : len() - lo[l + (lge - lgs)]; }
static u32 lend(u32 l) { return l + 1 < nlines() ? lstart(l + 1) - 1 : len(); }
static u8 *lst(u32 l) { return &ls[l < lgs ? l : l + (lge - lgs)]; }

static u32 lineof(u32 p) {
    u32 a = 0, b = nlines();
    while (b - a > 1) {
        u32 m = a + (b - a) / 2;
        if (lstart(m) <= p) a = m; else b = m;
    }
    return a;
}

static void gap_to(u32 p) {
    u32 n = len();
    if (p < gs) {
        memmove(buf + ge - (gs - p), buf + p, gs - p);
        ge -= gs - p;
        gs = p;
        while (lo[lgs - 1] > p) { lgs--; lge--; lo[lge] = n - lo[lgs]; ls[lge] = ls[lgs]; }
    } else if (p > gs) {
        memmove(buf + gs, buf + ge, p - gs);
        ge += p - gs;
        gs = p;
        while (lge < lcap && n - lo[lge] <= p) { lo[lgs] = n - lo[lge]; ls[lgs] = ls[lge]; lgs++; lge++; }
    }
}

static void room(u32 n) {
    if (ge - gs >= n) return;
    u32 add = n + bcap / 8 + 65536;
    if (add < n || add > UINT32_MAX - bcap) add = UINT32_MAX - bcap;
    buf = grow(buf, (size_t)bcap + add);
    memmove(buf + ge + add, buf + ge, bcap - ge);
    ge += add;
    bcap += add;
}

static void lroom(void) {
    if (lge > lgs) return;
    u32 add = lcap / 8 + 1024;
    lo = grow(lo, ((size_t)lcap + add) * sizeof *lo);
    ls = grow(ls, (size_t)lcap + add);
    memmove(lo + lge + add, lo + lge, (size_t)(lcap - lge) * sizeof *lo);
    memmove(ls + lge + add, ls + lge, lcap - lge);
    lge += add;
    lcap += add;
}

static void touch(int count) {      // line at the gap; count: number of lines changes
    u32 l = lgs - 1;
    if (hv > l) { hold = hv; hv = l; } else if (hv < l && hold > l) hold = l;
    if (count) hold = 0;
    if (d0 > l) d0 = l;
    if (count) d1 = UINT32_MAX; else if (d1 < l) d1 = l;
}

static void ins(u32 p, const char *s, u32 n) {
    for (u32 i = 0; i < nback; i++) if (back[i] >= p) back[i] += n;
    gap_to(p);
    room(n);
    touch(memchr(s, '\n', n) != NULL);
    memcpy(buf + gs, s, n);
    for (const char *q = s; (q = memchr(q, '\n', (size_t)(s + n - q))); ) {
        q++;
        lroom();
        lo[lgs++] = gs + (u32)(q - s);
    }
    gs += n;
}

static void del(u32 p, u32 n) {
    for (u32 i = 0; i < nback; i++) if (back[i] > p) back[i] = back[i] > p + n ? back[i] - n : p;
    gap_to(p);
    u32 tot = len(), e = lge;
    while (e < lcap && tot - lo[e] <= p + n) e++;
    touch(e != lge);
    lge = e;
    ge += n;
}

// Contiguous view of [a,b); only a range across the gap is copied. Valid until
// the next span() or edit.
static const char *span(u32 a, u32 b) {
    static str t;
    if (b <= gs) return buf + a;
    if (a >= gs) return buf + a + (ge - gs);
    t.n = 0;
    sadd(&t, buf + a, gs - a);
    sadd(&t, buf + ge, b - gs);
    return t.p;
}

// ---- undo ------------------------------------------------------------------

struct op { size_t data; u32 pos, n, group, cb; int isins; };   // cb: cursor before
static struct op *ops;
static size_t nops, opcap, uidx, saved;     // saved: uidx of the state on disk
static str udata;
static u32 group;

static u32 cur, anchor;             // selection = between the two while sel
static int sel;
static long want = -1;              // column that up/down aim for

enum { OTHER, TYPE, BACK, FWD };
static int lastkind;
static u32 lastpos;

static int modified(void) { return uidx != saved; }

static void push(int isins, u32 p, const char *s, u32 n) {
    struct op *o = nops ? &ops[nops - 1] : NULL;
    if (isins && o && o->isins && o->group == group && o->pos + o->n == p) {
        o->n += n;
    } else {
        if (nops == opcap) { opcap = opcap * 2 + 64; ops = grow(ops, opcap * sizeof *ops); }
        ops[nops++] = (struct op){ udata.n, p, n, group, cur, isins };
    }
    sadd(&udata, s, n);
    uidx = nops;
}

static void change(u32 p, u32 dn, const char *s, u32 n) {
    if (uidx < nops) {
        if (saved > uidx) saved = SIZE_MAX;
        udata.n = ops[uidx].data;
        nops = uidx;
    }
    if (dn) { push(0, p, span(p, p + dn), dn); del(p, dn); }
    if (n) { push(1, p, s, n); ins(p, s, n); }
}

// Runs of typing or deleting share a group and are undone together.
static void step(int kind) {
    if (kind == OTHER || kind != lastkind || cur != lastpos) group++;
    lastkind = kind;
}

static void replace(u32 a, u32 b, const char *s, u32 n, int kind) {
    step(kind);
    change(a, b - a, s, n);
    lastpos = cur = a + n;
    sel = 0;
    want = -1;
}

static int undo(void) {
    if (!uidx) return 0;
    u32 g = ops[uidx - 1].group;
    while (uidx && ops[uidx - 1].group == g) {
        struct op *o = &ops[--uidx];
        if (o->isins) del(o->pos, o->n); else ins(o->pos, udata.p + o->data, o->n);
        cur = o->cb;
    }
    lastkind = sel = 0;
    want = -1;
    return 1;
}

static int redo(void) {
    if (uidx == nops) return 0;
    u32 g = ops[uidx].group;
    while (uidx < nops && ops[uidx].group == g) {
        struct op *o = &ops[uidx++];
        if (o->isins) ins(o->pos, udata.p + o->data, o->n); else del(o->pos, o->n);
        cur = o->pos + (o->isins ? o->n : 0);
    }
    lastkind = sel = 0;
    want = -1;
    return 1;
}

// ---- characters ------------------------------------------------------------

#define BADCP UINT32_MAX

static u32 decode(const char *z, u32 n, u32 *l) {
    const u8 *s = (const u8 *)z;
    *l = 1;
    if (s[0] < 0x80) return s[0];
    u32 k = s[0] >= 0xf0 ? 4 : s[0] >= 0xe0 ? 3 : 2, c = s[0] & (0x7fu >> k);
    if (s[0] < 0xc2 || s[0] > 0xf4 || n < k) return BADCP;
    for (u32 i = 1; i < k; i++) {
        if ((s[i] & 0xc0) != 0x80) return BADCP;
        c = c << 6 | (s[i] & 0x3f);
    }
    if ((k == 3 && c < 0x800) || (k == 4 && (c < 0x10000 || c > 0x10ffff)) || (c >= 0xd800 && c < 0xe000)) return BADCP;
    *l = k;
    return c;
}

static int cwidth(u32 c) {
    static int ready;
    if (c < 0x300) return (c >= 0x20 && c < 0x7f) || c >= 0xa0 ? 1 : -1;
    if (!ready) { setlocale(LC_CTYPE, "C.UTF-8"); ready = 1; }     // slow, and most files never get here
    return wcwidth((wchar_t)c);
}

// Length of the screen character at s: base plus combining marks, joined emoji,
// flags. odd: must not reach the terminal as is (control byte, broken UTF-8).
static inline u32 clus(const char *s, u32 n, int *w, int *odd) {
    u8 c = (u8)s[0];
    *w = 1;
    *odd = 0;
    if (c >= 0x20 && c < 0x7f && (n < 2 || (u8)s[1] < 0x80)) return 1;
    u32 l, cp = decode(s, n, &l), prev = cp;
    int cw = cp == BADCP ? -1 : cwidth(cp);
    if (cw <= 0) { *odd = 1; *w = c < 0x20 || c == 0x7f ? 2 : 1; return l; }
    while (l < n && (u8)s[l] >= 0x80) {
        u32 l2, c2 = decode(s + l, n - l, &l2);
        int w2 = c2 == BADCP ? -1 : cwidth(c2);
        if (w2 < 0) break;
        if (c2 == 0xfe0f) cw = 2;
        else if (w2 == 0 || (c2 >= 0x1f3fb && c2 <= 0x1f3ff)) ;
        else if (prev == 0x200d && c2 >= 0x2190) cw = 2;
        else if (prev == cp && cp >= 0x1f1e6 && cp <= 0x1f1ff && c2 >= 0x1f1e6 && c2 <= 0x1f1ff) cw = 2;
        else break;
        l += l2;
        prev = c2;
    }
    *w = cw;
    return l;
}

static inline u32 adv(const char *s, u32 n, u32 i, u32 *col) {
    int w, odd;
    if (s[i] == '\t') { *col += TABW - *col % TABW; return i + 1; }
    i += clus(s + i, n - i, &w, &odd);
    *col += (u32)w;
    return i;
}

static u32 colat(u32 l, u32 p) {
    u32 a = lstart(l), n = lend(l) - a, col = 0;
    const char *s = span(a, a + n);
    for (u32 i = 0; i < p - a; ) i = adv(s, n, i, &col);
    return col;
}

struct vrow { u32 l, k, a, e, c0, c1, in; };     // screen row k of line l: its bytes a..e, columns c0 + in..c1, c0 is at the left edge
static int wrap = 1;                // break lines that are too long
static u32 tw = 1;                  // columns of text on the screen

// Finds the end of a screen row, e and c1: behind the last blank that fits, else inside the word.
// Blanks in front do not count, the last column is left to a blank or the cursor. c1 is only set if the line goes on.
static void rowend(const char *s, u32 n, struct vrow *v) {
    u32 i = v->a, c = v->c0 + v->in, end = v->c0 + (tw > 1 ? tw - 1 : 1), room = end - c, brk = 0, bcol = 0;
    v->e = n;
    if (!wrap) return;
    u32 k = n - i <= room ? n - i : room + 1;
    u8 ctl = 0, high = 0;
    for (u32 x = 0; x < k; x++) { u8 b = (u8)s[i + x]; ctl |= b < 0x20 || b == 0x7f; high |= b; }
    if (!ctl && n - i <= room) return;          // no character has more columns than bytes
    if (!ctl && !((high | (i + k < n ? (u8)s[i + k] : 0)) & 0x80)) {
        u32 b = 0;
        while (b < k && s[i + b] == ' ') b++;
        const char *q = memrchr(s + i + b, ' ', k - b);
        if (q) k = (u32)(q - s) + 1 - i; else if (b < k) k = room;
        v->e = i + k;
        v->c1 = c + k;
        return;
    }
    for (int text = 0; i < n; ) {
        u32 c2 = c, j = adv(s, n, i, &c2);
        int blank = s[i] == ' ' || s[i] == '\t';
        if (i > v->a && (blank ? c : c2) > end) {
            v->e = brk ? brk : i;
            v->c1 = brk ? bcol : c;
            return;
        }
        i = j;
        c = c2;
        text |= !blank;
        if (blank && text) { brk = i; bcol = c; }
    }
}

static void next_row(const char *s, u32 n, struct vrow *v) {    // the line goes on, as far in as it began, but half a row at most
    if (!v->k++) {
        u32 max = (tw - 1) / 2;
        for (u32 i = 0; i < n && v->in < max && (s[i] == ' ' || s[i] == '\t'); i++) v->in += s[i] == ' ' ? 1 : TABW - v->in % TABW;
        if (v->in > max) v->in = max;
    }
    v->a = v->e;
    v->c0 = v->c1 - v->in;
    rowend(s, n, v);
}

static struct vrow row_at(u32 l, u32 k, u32 p) {    // row k of line l or the one with p, whichever comes first, or the last one
    struct vrow r = { .l = l };
    u32 a = lstart(l), n = lend(l) - a;
    if (!wrap) { r.e = n; return r; }
    const char *s = span(a, a + n);
    for (rowend(s, n, &r); r.e < n && r.k != k && p - a >= r.e; ) next_row(s, n, &r);
    return r;
}

static int move_rows(u32 *l, u32 *k, long d) {      // 0: the text ends before that
    if (*l >= nlines()) { *l = nlines() - 1; *k = 0; }
    if (d < 0) {
        u32 up = (u32)-d;
        while (up > *k && *l) { up -= *k + 1; *k = row_at(--*l, UINT32_MAX, UINT32_MAX).k; }
        int ok = up <= *k;
        *k = ok ? *k - up : 0;
        return ok;
    }
    for (u32 to = *k + (u32)d; ; ++*l) {
        *k = row_at(*l, to, UINT32_MAX).k;
        if (*k == to || *l + 1 == nlines()) return *k == to;
        to -= *k + 1;
    }
}

static u32 apart(u32 l, u32 k, u32 l2, u32 k2, u32 max) {   // rows from one down to the other, may stop counting at max
    u32 d = 0;
    for (; l < l2 && d < max + k; l++) d += l < nlines() ? row_at(l, max + k, UINT32_MAX).k + 1 : 1;
    return d + k2 - k;
}

static u32 offat(u32 l, u32 k, u32 x) {     // what is in column x of a screen row
    struct vrow r = row_at(l, k, UINT32_MAX);
    u32 a = lstart(l), n = lend(l) - a, c = r.c0 + r.in, i = r.a;
    const char *s = span(a, a + n);
    while (i < r.e) {
        u32 c2 = c, j = adv(s, n, i, &c2);
        if (c2 - r.c0 > x || (j == r.e && j < n)) break;    // its end is the start of the next row
        i = j;
        c = c2;
    }
    return a + i;
}

static u32 nextc(u32 p) {
    u32 e = lend(lineof(p)), c = 0;
    if (p >= e) return p < len() ? p + 1 : p;
    return p + adv(span(p, e), e - p, 0, &c);
}

static u32 prevc(u32 p) {
    u32 a = lstart(lineof(p)), q = p, c = 0;
    if (p == a) return p ? p - 1 : 0;
    do q--; while (q > a && p - q < 128 && (u8)at(q) >= 0x80);
    const char *s = span(q, p);
    for (u32 i = 0, j; ; i = j) if ((j = adv(s, p - q, i, &c)) >= p - q) return q + i;
}

static int isw(char ch) {
    u8 c = (u8)ch;
    return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' || c >= 0x80;
}

static int issp(char c) { return c == ' ' || c == '\t' || c == '\n'; }

static u32 wordr(u32 p) {
    u32 n = len();
    if (p < n && isw(at(p))) while (p < n && isw(at(p))) p++;
    else while (p < n && !isw(at(p)) && !issp(at(p))) p++;
    while (p < n && issp(at(p))) p++;
    return p;
}

static u32 wordl(u32 p) {
    while (p && issp(at(p - 1))) p--;
    if (p && isw(at(p - 1))) while (p && isw(at(p - 1))) p--;
    else while (p && !isw(at(p - 1)) && !issp(at(p - 1))) p--;
    return p;
}

// ---- highlighting ----------------------------------------------------------

enum { DEF, COM, STR, NUM, KEY, TYP, FUN, TAG, LINK = 8, BOLD = 16, ITALIC = 32, PAIR = 64 };    // a colour plus styles
static const char *const sgr[] = { "39", "38;5;245", "32", "33", "35", "36", "34", "34" };

enum {
    MLDQ = 1, MLBT = 2,             // "..." / backticks may span lines
    TRIPLE = 4,                     // Python quotes
    RUSTQ = 8,                      // 'a is a lifetime, r#""# a raw string
    LAX = 16,                       // a quote counts only if it closes and follows no letter
    VAR = 32,                       // $var
    PRE = 64,                       // #include
    HASHWS = 128,                   // a comment needs whitespace in front
    COLKEY = 256, EQKEY = 512,      // key: / key =
    SECT = 1024, FIRSTW = 2048,     // [section] / first word of the line
    CALLS = 4096, NOCASE = 8192, DASH = 16384, RAWBT = 32768,
    MD = 1 << 16, XML = 1 << 17, DIFF = 1 << 18, USETAB = 1 << 19,
};

struct lang { const char *names, *lc, *bo, *bc, *q; u32 fl; const char *kw, *ty; };

static const struct lang langs[] = {
    { " .c .h .cc .cpp .cxx .hpp .hh .ino .glsl ", "//", "/*", "*/", "\"'", PRE | CALLS,
      " alignas auto break case catch class const constexpr continue default delete do else enum explicit extern false for friend goto if inline namespace new noexcept nullptr operator override private protected public register restrict return sizeof static static_assert struct switch template this throw true try typedef typename union using virtual volatile while NULL ",
      " bool char double float int int8_t int16_t int32_t int64_t long off_t short signed size_t ssize_t uint8_t uint16_t uint32_t uint64_t unsigned void wchar_t string vector " },
    { " .rs ", "//", "/*", "*/", "\"'", MLDQ | RUSTQ | CALLS,
      " as async await break const continue crate dyn else enum extern false fn for if impl in let loop match mod move mut pub ref return self static struct super trait true type unsafe use where while ",
      " Self bool char f32 f64 i8 i16 i32 i64 i128 isize str u8 u16 u32 u64 u128 usize Box Err None Ok Option Result Some String Vec " },
    { " .py .pyi SConstruct ", "#", NULL, NULL, "\"'", TRIPLE | CALLS,
      " False None True and as assert async await break case class continue def del elif else except finally for from global if import in is lambda match nonlocal not or pass raise return try while with yield ",
      " bool bytes dict float int list object self set str tuple " },
    { " .js .mjs .cjs .jsx .ts .tsx .mts ", "//", "/*", "*/", "\"'`", MLBT | CALLS,
      " abstract as async await break case catch class const continue default delete do else enum export extends false finally for from function get if implements import in instanceof interface let new null of private protected public readonly return set static super switch this throw true try type typeof undefined var void while yield ",
      " Array Boolean Date Error JSON Map Math Number Object Promise RegExp Set String any boolean never number string unknown " },
    { " .json .jsonc .webmanifest .map ", "//", "/*", "*/", "\"", COLKEY, " true false null ", NULL },
    { " .java .kt .kts .cs .swift .gradle .dart .scala ", "//", "/*", "*/", "\"'", CALLS,
      " abstract as assert break by case catch class companion const constructor continue data default do else enum extends false final finally for foreach fun func get guard if implements import in init instanceof interface internal is lateinit let native new null object open operator out override package private protected public readonly record return sealed set static struct super suspend switch synchronized this throw throws transient true try typealias using val var volatile when where while yield ",
      " Any Array Boolean Byte Char Double Float Int Integer List Long Map Object Set Short String Unit bool boolean byte char double float int long short string void " },
    { " .go ", "//", "/*", "*/", "\"'`", MLBT | RAWBT | CALLS | USETAB,
      " break case chan const continue default defer else fallthrough false for func go goto if import interface iota map nil package range return select struct switch true type var ",
      " any bool byte error float32 float64 int int8 int16 int32 int64 rune string uint uint8 uint16 uint32 uint64 uintptr " },
    { " .sh .bash .zsh .ash .env .bashrc .bash_profile .bash_logout .profile .zshrc .blerc .install .ebuild PKGBUILD bashrc bash_profile blerc profile ",
      "#", NULL, NULL, "\"'", VAR | HASHWS,
      " alias break case continue declare do done elif else esac eval exec exit export fi for function if in local readonly return select set shift shopt source then trap unalias unset until while ", NULL },
    { " .lua ", "--", "--[[", "]]", "\"'", CALLS,
      " and break do else elseif end false for function goto if in local nil not or repeat return then true until while ", NULL },
    { " .sql ", "--", "/*", "*/", "'\"", NOCASE | CALLS,
      " add all alter and as asc between by case check column commit constraint create cross database default delete desc distinct drop else end exists foreign from full group having if in index inner insert into is join key left like limit not null offset on or order outer primary references replace returning right rollback select set table then transaction trigger union unique update using values view when where with ",
      " bigint blob boolean char date decimal int integer json numeric real serial text timestamp varchar " },
    { " .html .htm .xml .svg .xhtml .vue .svelte .plist .ui ", NULL, "<!--", "-->", "\"'", XML, NULL, NULL },
    { " .css .scss .less ", NULL, "/*", "*/", "\"'", DASH, " important ", NULL },
    { " .yml .yaml ", "#", NULL, NULL, "\"'", LAX | HASHWS | COLKEY, " true false null yes no on off ", NULL },
    { " .toml .ini .service .timer .socket .mount .target .path .network .netdev .desktop .properties .editorconfig .gitconfig ",
      "#", NULL, NULL, "\"'", LAX | HASHWS | EQKEY | SECT, " true false yes no ", NULL },
    { " .md .markdown ", NULL, NULL, NULL, "", MD, NULL, NULL },
    { " .diff .patch ", NULL, NULL, NULL, "", DIFF, NULL, NULL },
    { " Makefile makefile GNUmakefile .mk ", "#", NULL, NULL, "\"'", LAX | VAR | HASHWS | COLKEY | EQKEY | USETAB,
      " define else endef endif export ifdef ifeq ifndef ifneq include ", NULL },
    { " COMMIT_EDITMSG MERGE_MSG TAG_EDITMSG ", "#", NULL, NULL, "", HASHWS, NULL, NULL },
    { " .conf .cfg .rules .nanorc .inputrc .gitignore .gitattributes .caddy .nft Caddyfile Dockerfile Containerfile config nanorc fstab hosts ",
      "#", NULL, NULL, "\"'", LAX | VAR | HASHWS | EQKEY | SECT | FIRSTW, " true false yes no on off ", NULL },
};
#define NLANG (sizeof langs / sizeof *langs)

static const struct lang *lang;
static u8 plain[256];               // bytes that cannot change the state
static int multi;                   // the language has constructs across lines

static const struct lang *byname(const char *name) {
    static str k;
    k.n = 0;
    fmt(&k, " %s ", name);
    sadd(&k, "", 1);
    for (size_t i = 0; i < NLANG; i++) if (strstr(langs[i].names, k.p)) return &langs[i];
    return NULL;
}

#define NWORDS 512
struct wtab { struct { const char *w; u8 n, col; } e[NWORDS]; };    // hash table of words
static struct wtab words;           // kw and ty of the language

static u32 hash(const char *w, u32 n) {
    u32 h = n;
    for (u32 i = 0; i < n; i++) h = h * 33 ^ (u8)w[i];
    return h ^ h >> 9;
}

static void add_words(struct wtab *t, const char *list, int col) {
    for (const char *p = list, *e; p && *++p; p = e) {
        e = strchr(p, ' ');
        u32 n = (u32)(e - p), h = hash(p, n);
        while (t->e[h % NWORDS].n) h++;
        t->e[h % NWORDS].w = p;
        t->e[h % NWORDS].n = (u8)n;
        t->e[h % NWORDS].col = (u8)col;
    }
}

static int word(const struct wtab *t, const char *w, u32 n, int nocase) {   // its col, 0: not in there
    char k[20];
    if (n > sizeof k) return 0;
    for (u32 i = 0; i < n; i++) k[i] = nocase && w[i] >= 'A' && w[i] <= 'Z' ? (char)(w[i] | 32) : w[i];
    for (u32 h = hash(k, n); t->e[h % NWORDS].n; h++)
        if (t->e[h % NWORDS].n == n && !memcmp(t->e[h % NWORDS].w, k, n)) return t->e[h % NWORDS].col;
    return 0;
}

static const struct lang *lang_for(const char *path) {
    const char *base = strrchr(path, '/'), *ext;
    const struct lang *g = byname(base = base ? base + 1 : path);
    return !g && (ext = strrchr(base, '.')) ? byname(ext) : g;
}

static void set_lang(const struct lang *g) {
    lang = g;
    if (!lang) return;
    memset(&words, 0, sizeof words);
    add_words(&words, lang->kw, KEY);
    add_words(&words, lang->ty, TYP);
    memset(plain, 1, sizeof plain);
    for (const char *q = lang->q; *q; q++) plain[(u8)*q] = 0;
    if (lang->lc) plain[(u8)*lang->lc] = 0;
    if (lang->bo) plain[(u8)*lang->bo] = 0;
    if (lang->fl & RUSTQ) plain['r'] = plain['b'] = 0;
    multi = lang->bo || lang->fl & (MLDQ | MLBT | TRIPLE | RUSTQ | MD | XML);
}

static void pick_lang(const char *path) {
    lang = lang_for(path);
    if (!lang && len() > 2 && at(0) == '#' && at(1) == '!') {
        char l[128];
        u32 n = lend(0) < sizeof l - 1 ? lend(0) : sizeof l - 1;
        memcpy(l, span(0, n), n);
        l[n] = 0;
        lang = byname(strstr(l, "python") ? ".py" : strstr(l, "node") || strstr(l, "bun") || strstr(l, "deno") ? ".js"
                      : strstr(l, "lua") ? ".lua" : strstr(l, "sh") ? ".sh" : "");
    }
    if (!lang && !strncmp(path, "/etc/", 5)) lang = byname(".conf");
    if (len() > HLFILE) lang = NULL;
    hv = hold = d0 = 0;
    d1 = UINT32_MAX;
    set_lang(lang);
}

static int has(const char *s, u32 n, u32 i, const char *t) {
    if (!t || i >= n || s[i] != *t) return 0;
    size_t k = strlen(t);
    return n - i >= k && !memcmp(s + i, t, k);
}

static u8 *hc;                      // colour per byte, NULL: only the state counts
static void paint(u32 a, u32 b, int col) { if (hc) memset(hc + a, col, b - a); }

// States: 0 none, 1 comment, 2/3 triple " ', 4/5/6 " ' backtick, 8+n raw string
// with n hashes. Returns one past the closing quote, n + 1 if it stays open.
static u32 strend(const char *s, u32 n, u32 i, int st) {
    char q = st == 2 || st == 4 || st >= 8 ? '"' : st == 6 ? '`' : '\'';
    int esc = st < 8 && !(st == 5 && lang->fl & VAR) && !(st == 6 && lang->fl & RAWBT);
    for (; i < n; i++) {
        if (s[i] == '\\' && esc) { i++; continue; }
        if (s[i] != q) continue;
        if (st < 4) {
            if (n - i > 2 && s[i + 1] == q && s[i + 2] == q) return i + 3;
            continue;
        }
        u32 h = st < 8 ? 0 : (u32)st - 8, k = 0;
        while (k < h && i + 1 + k < n && s[i + 1 + k] == '#') k++;
        if (k == h) return i + 1 + h;
    }
    return n + 1;
}

static u32 varend(const char *s, u32 n, u32 i) {
    u32 j = i + 1;
    if (j < n && s[j] == '{') { while (j < n && s[j] != '}') j++; return j < n ? j + 1 : n; }
    if (j < n && isw(s[j])) { while (j < n && isw(s[j])) j++; return j; }
    return j < n && memchr("@#?*!$<^-", s[j], 9) ? j + 1 : j;
}

// End of the key in front of : or =, 0 if the line has none.
static u32 keyend(const char *s, u32 n, u32 b) {
    for (u32 j = b; j < n; j++) {
        if (s[j] == '=' && lang->fl & EQKEY) {
            while (j > b && memchr(" \t+?:", s[j - 1], 5)) j--;
            return j;
        }
        if (s[j] == ':' && lang->fl & COLKEY && (j + 1 == n || s[j + 1] == ' ')) return j;
        if (!isw(s[j]) && !memchr(" \t-./$()%@*~+?:[]", s[j], 17)) return 0;
    }
    return 0;
}

static u32 md_pair(const char *s, u32 n, u32 i, char close) {   // one past the bracket that closes s[i], 0: none
    int d = 0;
    for (u32 j = i; j < n && d < 3; j++) {      // the depth limit keeps [[[[... linear
        if (s[j] == '\\') j++;
        else if (s[j] == s[i]) d++;
        else if (s[j] == close && !--d) return j + 1;
    }
    return 0;
}

// A link at i: [text](address "title") or a bare address. Returns its end, 0: none.
// The address is at ua..ub.
static u32 md_link(const char *s, u32 n, u32 i, u32 *ua, u32 *ub) {
    u32 j = i, e;
    if (s[i] == '[') {
        if (!(j = md_pair(s, n, i, ']')) || j == n || s[j] != '(' || !(e = md_pair(s, n, j, ')'))) return 0;
        char stop = s[++j] == '<' ? '>' : ' ';
        if (stop == '>') j++;
        for (*ua = j; j + 1 < e && s[j] != stop; ) j++;
        *ub = j;
        return e;
    }
    if (!has(s, n, i, "https://") && !has(s, n, i, "http://")) return 0;
    for (int d = 0; j < n && (u8)s[j] > ' ' && !memchr("<>\"`|", s[j], 5); j++)
        if (s[j] == '(') d++; else if (s[j] == ')' && d-- == 0) break;      // (http://...) but .../a_(b)
    while (memchr(".,;:!?'*_]", s[j - 1], 10)) j--;
    *ua = i;
    *ub = j;
    return j > i + 8 ? j : 0;
}

static u32 md_close(const char *s, u32 n, u32 i, u32 r) {   // where the text behind r marks at i ends, 0: nowhere
    const char *e;
    for (u32 p = i + r, q; p < n; p += q) {
        for (q = 0; p + q < n && s[p + q] == s[i]; ) q++;
        if (q) {
            if ((q == r || q == 3) && !issp(s[p - 1]) && (s[i] == '*' || p + q == n || !isw(s[p + q]))) return p + q - r;
        } else if (s[p] == '`' && (e = memchr(s + p + 1, '`', n - p - 1))) q = (u32)(e - s) + 1 - p;
        else q = s[p] == '\\' ? 2 : 1;
    }
    return 0;
}

static void md_text(const char *s, u32 i, u32 n, int col) {     // col: what surrounds i..n
    const char *q;
    int style = col & ~7;
    for (u32 j, e, r, ua, ub, dead = 0; i < n; i = j) {         // dead: marks that nothing closes any more
        j = i + 1;
        if (s[i] == '\\') j++;
        else if (s[i] == '`') {
            if (!(q = memchr(s + j, '`', n - j))) continue;
            j = (u32)(q - s) + 1;
            paint(i, j, style | STR);
        } else if (s[i] == '*' || s[i] == '_') {                // *italic* **bold** ***both***
            while (j < n && s[j] == s[i]) j++;
            r = j - i;
            u32 bit = 1u << (r & 3) << (s[i] == '_' ? 4 : 0);
            if (r > 3 || j == n || issp(s[j]) || dead & bit || (s[i] == '_' && i && isw(s[i - 1]))) continue;
            if (!(e = md_close(s, n, i, r))) { dead |= bit; continue; }
            int c = col | (r & 1 ? ITALIC : 0) | (r & 2 ? BOLD : 0);
            paint(i, j = e + r, c);
            md_text(s, i + r, e, c);
        } else if ((e = md_link(s, n, i, &ua, &ub))) {
            j = e;
            if (s[i] == '[') {
                paint(i, j, style | COM);
                e = ua - (s[ua - 1] == '<' ? 3 : 2);
                paint(i + 1, e, style | FUN | LINK);
                md_text(s, i + 1, e, style | FUN | LINK);
            }
            paint(ua, ub, style | (s[i] == '[' ? COM : FUN) | LINK);
        }
    }
}

static int hl_md(const char *s, u32 n, int st) {
    u32 b = 0;
    while (b < n && s[b] == ' ') b++;
    if (has(s, n, b, "```") || has(s, n, b, "~~~")) { paint(0, n, STR); return !st; }
    if (st) { paint(0, n, STR); return 1; }
    if (!hc || b == n) return 0;
    int col = s[b] == '#' ? KEY : s[b] == '>' ? COM : DEF;
    paint(0, n, col);
    if (n - b > 1 && s[b + 1] == ' ' && memchr("-*+", s[b], 3)) paint(b, b + 1, NUM), b++;
    md_text(s, b, n, col);
    return 0;
}

static int hl_xml(const char *s, u32 n, int st) {   // 2: inside a tag
    for (u32 i = 0; i < n; ) {
        u32 j = i;
        const char *e;
        if (st == 1 || (st == 0 && has(s, n, i, "<!--"))) {
            e = memmem(s + i, n - i, "-->", 3);
            j = e ? (u32)(e - s) + 3 : n;
            paint(i, j, COM);
            if (!e) return 1;
            st = 0;
        } else if (st == 0) {
            if (!(e = memchr(s + i, '<', n - i))) return 0;
            i = (u32)(e - s);
            j = i + 1;
            if (has(s, n, i, "<!--")) continue;
            if (j < n && (isw(s[j]) || memchr("/!?", s[j], 3))) {
                j++;
                while (j < n && (isw(s[j]) || s[j] == '-' || s[j] == ':')) j++;
                paint(i, j, KEY);
                st = 2;
            }
        } else if (s[i] == '>') {
            paint(i, ++j, KEY);
            st = 0;
        } else if (s[i] == '"' || s[i] == '\'') {
            e = memchr(s + i + 1, s[i], n - i - 1);
            j = e ? (u32)(e - s) + 1 : n;
            paint(i, j, STR);
        } else if (isw(s[i])) {
            while (j < n && (isw(s[j]) || s[j] == '-' || s[j] == ':')) j++;
            paint(i, j, TYP);
        } else {
            if (s[i] == '/' || s[i] == '?') paint(i, i + 1, KEY);
            j++;
        }
        i = j;
    }
    return st;
}

static int hl(const char *s, u32 n, int st, u8 *c) {
    u32 fl = lang->fl, i = 0, j;
    hc = c;
    paint(0, n, DEF);
    if (n > HLMAX) return st;
    if (!c && !multi) return 0;
    if (fl & MD) return hl_md(s, n, st);
    if (fl & XML) return hl_xml(s, n, st);
    if (fl & DIFF) {
        if (n) paint(0, n, s[0] == '+' ? STR : s[0] == '-' ? KEY : s[0] == '@' ? FUN : s[0] == ' ' ? DEF : COM);
        return 0;
    }
    if (st == 1) {
        const char *e = memmem(s, n, lang->bc, strlen(lang->bc));
        i = e ? (u32)(e - s) + (u32)strlen(lang->bc) : n;
        paint(0, i, COM);
        if (!e) return 1;
    } else if (st) {
        i = strend(s, n, 0, st);
        paint(0, i > n ? n : i, STR);
        if (i > n) return st;
    } else if (c) {
        u32 b = 0;
        while (b < n && (s[b] == ' ' || s[b] == '\t')) b++;
        if (b < n && s[b] == '#' && fl & PRE) {
            for (i = b + 1; i < n && s[i] == ' '; ) i++;
            while (i < n && isw(s[i])) i++;
            paint(b, i, KEY);
        } else if (b < n && s[b] == '[' && fl & SECT && s[n - 1] == ']' && !memchr(s, ',', n)) {
            paint(b, n, TYP);
            return 0;
        } else if (b < n && s[b] != '#') {
            if (fl & COLKEY) while (has(s, n, b, "- ")) b += 2;
            if (fl & (COLKEY | EQKEY) && !lang->bo && (j = keyend(s, n, b))) paint(b, i = j, TAG);
            else if (fl & FIRSTW && isw(s[b])) {
                for (i = b; i < n && !issp(s[i]); ) i++;
                paint(b, i, KEY);
            }
        }
    }
    while (i < n) {
        char ch = s[i];
        if (!c && plain[(u8)ch]) { i++; continue; }
        if (has(s, n, i, lang->bo)) {
            size_t k = strlen(lang->bo);
            const char *e = memmem(s + i + k, n - i - k, lang->bc, strlen(lang->bc));
            j = e ? (u32)(e - s) + (u32)strlen(lang->bc) : n;
            paint(i, j, COM);
            if (!e) return 1;
        } else if (has(s, n, i, lang->lc) && (!(fl & HASHWS) || !i || issp(s[i - 1]) || s[i - 1] == ';')) {
            paint(i, n, COM);
            return 0;
        } else if (ch && strchr(lang->q, ch)) {
            int t = ch == '"' ? 4 : ch == '\'' ? 5 : 6;
            if (fl & LAX && i && isw(s[i - 1])) { i++; continue; }
            if (fl & RUSTQ && t == 5) {
                u32 l = 1;
                if (i + 1 < n && s[i + 1] != '\\') decode(s + i + 1, n - i - 1, &l);
                if (i + 1 >= n || (s[i + 1] != '\\' && (i + 1 + l >= n || s[i + 1 + l] != '\''))) {
                    for (j = i + 1; j < n && isw(s[j]); ) j++;
                    paint(i, j, TYP);
                    i = j;
                    continue;
                }
            }
            if (fl & TRIPLE && n - i > 2 && s[i + 1] == ch && s[i + 2] == ch) j = strend(s, n, i + 3, t -= 2);
            else j = strend(s, n, i + 1, t);
            if (j > n) {
                if (fl & LAX) { i++; continue; }
                paint(i, n, STR);
                return t < 4 || (t == 4 && fl & MLDQ) || (t == 6 && fl & MLBT) ? t : 0;
            }
            paint(i, j, STR);
            if (c && fl & COLKEY) {
                u32 k = j;
                while (k < n && s[k] == ' ') k++;
                if (k < n && s[k] == ':') paint(i, j, TAG);
            }
            if (c && fl & VAR && t == 4)
                for (u32 k = i + 1; k + 1 < j; ) {
                    if (s[k] == '\\') { k += 2; continue; }
                    if (s[k] != '$') { k++; continue; }
                    u32 v = varend(s, j - 1, k);
                    paint(k, v, TAG);
                    k = v;
                }
        } else if (isw(ch) && !(ch >= '0' && ch <= '9')) {
            for (j = i + 1; j < n && (isw(s[j]) || (fl & DASH && s[j] == '-')); ) j++;
            if (fl & RUSTQ && j < n && (j - i == 1 || (j - i == 2 && ch == 'b')) && (!i || !isw(s[i - 1])) && s[j - 1] == 'r' && (s[j] == '#' || s[j] == '"')) {
                u32 h = 0;
                while (j + h < n && s[j + h] == '#') h++;
                if (j + h < n && s[j + h] == '"' && h < 200) {
                    j = strend(s, n, j + h + 1, 8 + (int)h);
                    paint(i, j > n ? n : j, STR);
                    if (j > n) return 8 + (int)h;
                    i = j;
                    continue;
                }
            }
            if (fl & TRIPLE && j < n && j - i <= 2 && (s[j] == '"' || s[j] == '\'')) paint(i, j, STR);
            else if (c) {
                int col = word(&words, s + i, j - i, fl & NOCASE);
                if (col) paint(i, j, col);
                else if (fl & CALLS && j < n && s[j] == '(') paint(i, j, FUN);
                else if ((fl & VAR && j < n && s[j] == '=') || (fl & DASH && j < n && s[j] == ':')) paint(i, j, TAG);
            }
        } else if ((ch >= '0' && ch <= '9') || (ch == '#' && fl & DASH)) {
            for (j = i + 1; j < n && (isw(s[j]) || (s[j] == '.' && j + 1 < n && s[j + 1] >= '0' && s[j + 1] <= '9')); ) j++;
            paint(i, j, NUM);
        } else if (ch == '$' && fl & VAR) {
            paint(i, j = varend(s, n, i), TAG);
        } else if (ch == '@' && !(fl & RUSTQ)) {
            for (j = i + 1; j < n && isw(s[j]); ) j++;
            if (j > i + 1) paint(i, j, TYP);
        } else j = i + 1;
        i = j;
    }
    return 0;
}

static void known(u8 st) {          // the state behind line hv; if an edit did not change it, those after it still hold
    u8 *p = lst(hv + 1);
    hv = hv < hold && *p == st ? hold : hv + 1;
    *p = st;
}

static void states(u32 l) {         // make the state at the start of line l known
    while (hv < l) {
        u32 a = lstart(hv), b = lend(hv);
        known((u8)hl(span(a, b), b - a, *lst(hv), NULL));
    }
}

static char *link_at(u32 p) {       // address of the Markdown link at p, NULL: none
    static str u;
    if (!lang || !(lang->fl & MD)) return NULL;
    u32 l = lineof(p), a = lstart(l), n = lend(l) - a, ua, ub;
    states(l);
    if (*lst(l) || n > HLMAX) return NULL;
    const char *s = span(a, a + n), *q;
    for (u32 i = 0, e; i < n && a + i <= p; i = e) {
        if ((e = md_link(s, n, i, &ua, &ub))) {
            if (p >= a + e) continue;
            u.n = 0;
            sadd(&u, s + ua, ub - ua);
            sadd(&u, "", 1);
            return u.p;
        }
        e = i + (s[i] == '\\' ? 2 : 1);
        if (s[i] == '`' && (q = memchr(s + e, '`', n - e))) e = (u32)(q - s) + 1;
    }
    return NULL;
}

static char *cur_link(void) {       // also right behind it
    char *u = link_at(cur);
    return u || !cur || at(cur - 1) == '\n' ? u : link_at(cur - 1);
}

static int code(void) { return lang && !(lang->fl & LAX) && lang->fl & (CALLS | VAR); }      // names have definitions

// ---- file ------------------------------------------------------------------

static char *name;                  // as given, NULL: none yet
static const char *msg = "";
static int crlf, isnew, tabs, iw = 4;       // iw: columns per indent
static struct stat disk;            // what the file looked like when read or written

static void say(const char *f, ...) {
    static str s;
    va_list ap;
    va_start(ap, f);
    s.n = 0;
    vfmt(&s, f, ap);
    va_end(ap);
    sadd(&s, "", 1);
    msg = s.p;
}

static void die(const char *what, const char *why) {
    str o = { 0 };
    fmt(&o, "cano: %s: %s\n", what, why);
    wall(2, o.p, o.n);
    exit(1);
}

static void index_lines(u32 n) {    // text sits behind the gap, cursor at 0
    size_t have = 2048 + n / 32, k = 1024;
    lo = grow(lo, have * sizeof *lo);
    lo[0] = 0;
    lgs = 1;
    lge = 1024;
    const char *b = buf + ge;
    u32 i = 0;
#ifdef __SSE2__                     // lines are short, so this beats one memchr() per line
    for (const __m128i nl = _mm_set1_epi8('\n'); n - i >= 64; i += 64) {
        uint64_t m = 0;
        for (u32 j = 0; j < 4; j++)
            m |= (uint64_t)_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_loadu_si128((const __m128i *)(b + i) + j), nl)) << 16 * j;
        if (have - k < 64) { have += have / 2; lo = grow(lo, have * sizeof *lo); }
        for (; m; m &= m - 1) lo[k++] = n - i - (u32)__builtin_ctzll(m) - 1;
    }
#endif
    for (const char *q = b + i; (q = memchr(q, '\n', (size_t)(b + n - q))); ) {
        q++;
        if (k == have) { have += have / 2; lo = grow(lo, have * sizeof *lo); }
        lo[k++] = n - (u32)(q - b);
    }
    lcap = (u32)k;
    ls = grow(ls, k);
    ls[0] = 0;
    hv = hold = 0;
}

static void guess_indent(void) {
    u32 t = 0, s = 0, min = 8;
    for (u32 l = 0; l < nlines() && l < 2000; l++) {
        u32 a = lstart(l), e = lend(l), k = 0;
        if (a < e && at(a) == '\t') t++;
        while (a + k < e && k < 9 && at(a + k) == ' ') k++;
        if (k >= 2 && k <= 8 && k % 2 == 0 && a + k < e) { s++; if (k < min) min = k; }
    }
    tabs = t > s || (!t && !s && lang && lang->fl & USETAB);
    if (s) iw = (int)min;
}

static void load(void) {
    u32 gap = 65536;
    size_t have = gap + 4096, n = gap;
    int fd = name ? open(name, O_RDONLY | O_CLOEXEC) : -1;
    if (name && fd < 0 && errno != ENOENT) die(name, strerror(errno));
    isnew = fd < 0;
    if (fd >= 0) {
        if (fstat(fd, &disk)) die(name, strerror(errno));
        if (S_ISDIR(disk.st_mode)) die(name, "is a directory");
        if (disk.st_size > MAXLEN) die(name, "File too big (max. 4 GB)");
        have = gap + (size_t)disk.st_size + 4096;
    }
    buf = grow(NULL, have);
    while (fd >= 0) {               // /proc files report size 0, so read to the end
        if (n == have) { have += have / 2; buf = grow(buf, have); }
        ssize_t r = read(fd, buf + n, have - n);
        if (r < 0 && errno == EINTR) continue;
        if (r < 0) die(name, strerror(errno));
        if (!r) break;
        n += (size_t)r;
        if (n - gap > MAXLEN) die(name, "File too big (max. 4 GB)");
    }
    if (fd >= 0) close(fd);
    gs = 0;
    ge = gap;
    bcap = (u32)n;
    index_lines(len());
    if (nlines() > 1 && lend(0) > 0 && at(lend(0) - 1) == '\r') {
        // CRLF is hidden while editing, but only if really every line has it.
        u32 l = 0;
        while (l + 1 < nlines() && lend(l) > lstart(l) && at(lend(l) - 1) == '\r') l++;
        if (l + 1 == nlines()) {
            char *w = buf + ge, *e = buf + bcap;
            for (char *r = w; r < e; r++) if (!(*r == '\r' && r + 1 < e && r[1] == '\n')) *w++ = *r;
            bcap = (u32)(w - buf);
            crlf = 1;
            index_lines(len());
        }
    }
    pick_lang(name ? name : "");
    guess_indent();
    if (len() && memchr(buf + ge, 0, len() < 8192 ? len() : 8192)) say("Binary file");
    else if (name && !isnew && access(name, W_OK)) say("Read-only");
    else if (name && isnew) say("New file");
}

static int writeout(int fd) {
    if (!crlf) return wall(fd, buf, gs) || wall(fd, buf + ge, bcap - ge) ? -1 : 0;
    str o = { 0 };
    int r = 0;
    for (u32 l = 0, n = nlines(); l < n && !r; l++) {
        u32 a = lstart(l), b = lend(l);
        sadd(&o, span(a, b), b - a);
        if (l + 1 < n) sadd(&o, "\r\n", 2);
        if (o.n > 65536 || l + 1 == n) { r = wall(fd, o.p, o.n); o.n = 0; }
    }
    free(o.p);
    return r;
}

// Write next to the file and rename, so a crash or a full disk cannot leave half
// a file. 1: not possible here (hard link, ACL, foreign owner, mount point).
static int save_rename(const char *path, const struct stat *st) {
    static str tmp;
    const char *base = strrchr(path, '/') + 1;
    if (!S_ISREG(st->st_mode) || st->st_nlink > 1 || listxattr(path, NULL, 0) > 0) return 1;
    tmp.n = 0;
    sadd(&tmp, path, (size_t)(base - path));
    fmt(&tmp, ".%s.XXXXXX", base);
    sadd(&tmp, "", 1);
    int fd = mkostemp(tmp.p, O_CLOEXEC), r = 1;
    if (fd < 0) return 1;
    struct stat own;
    if (fstat(fd, &own) || ((own.st_uid != st->st_uid || own.st_gid != st->st_gid) && fchown(fd, st->st_uid, st->st_gid))
        || fchmod(fd, st->st_mode & 07777)) goto out;
    r = -1;
    if (writeout(fd) || fsync(fd)) goto out;
    r = rename(tmp.p, path) ? 1 : 0;
out:;
    int e = errno;
    close(fd);
    if (r) unlink(tmp.p);
    errno = e;
    return r;
}

static int save_inplace(const char *path) {
    int fd = open(path, O_WRONLY | O_CREAT | O_CLOEXEC, 0666), r = -1;
    if (fd < 0) return -1;
    gap_to(len());                  // sysfs wants everything in one write
    struct stat st;
    if (!writeout(fd) && !fstat(fd, &st)) {
        off_t end = lseek(fd, 0, SEEK_CUR);
        r = S_ISREG(st.st_mode) && (ftruncate(fd, end) || (fsync(fd) && errno != EINVAL)) ? -1 : 0;
    }
    int e = errno;
    if (close(fd) && !r) { r = -1; e = errno; }
    errno = e;
    return r;
}

static int ask(const char *q);
static int prompt(const char *label, str *s);

static int save(void) {
    struct stat st;
    if (!name) {
        static str s;
        if (!prompt("Save as: ", &s) || !s.n) return 0;
        sadd(&s, "", 1);
        if (!stat(s.p, &st) && ask("File exists. Overwrite? (y/n)") != 'y') { s.n--; return 0; }
        name = strdup(s.p);
        pick_lang(name);
        isnew = 1;
        disk = (struct stat){ 0 };
    }
    char path[PATH_MAX];
    int there = !stat(name, &st) && realpath(name, path), r = 1;
    if (there && !isnew) {
        if (st.st_mtim.tv_sec != disk.st_mtim.tv_sec || st.st_mtim.tv_nsec != disk.st_mtim.tv_nsec || st.st_size != disk.st_size) {
            if (ask("File was changed by another program. Overwrite? (y/n)") != 'y') return 0;
        } else if (!modified()) { say("No changes"); return 1; }
    }
    if (isnew && len() && at(len() - 1) != '\n') { step(OTHER); change(len(), 0, "\n", 1); }
    if (there && access(path, W_OK)) r = -1;
    else if (there) r = save_rename(path, &st);
    if (r == 1) r = save_inplace(there ? path : name);
    if (r) { say("Not saved: %s", strerror(errno)); return 0; }
    stat(name, &disk);
    isnew = 0;
    saved = uidx;
    lastkind = 0;
    say("Saved, %u lines", nlines() - (len() && at(len() - 1) == '\n'));
    return 1;
}

// ---- terminal --------------------------------------------------------------

#define ON "\033[?1049h\033[?7l\033[?2004h\033[?1002h\033[?1006h\033[22;0t"
#define OFF "\033[23;0t\033[?1006l\033[?1002l\033[?2004l\033[?7h\033[?25h\033[0m\033[?1049l"

// Kitty keyboard protocol: every key as CSI ... u, also Shift alone and releases.
// The answer to the question at the end tells whether the terminal knows it.
#define KEYS_ON "\033[>31u\033[?u"
#define KEYS_OFF "\033[<u"

static struct termios tty0;
static int raw, console;            // console: of Linux, would print the above
static int kitty;                   // the terminal speaks it
static int light;                   // its background is bright
static volatile sig_atomic_t resized = 1, quitsig;
static str out;                     // goes to the terminal with the next draw

static void restore(void) {
    if (!raw) return;
    raw = 0;
    if (!console) wall(1, KEYS_OFF, sizeof KEYS_OFF - 1);
    wall(1, OFF, sizeof OFF - 1);
    tcsetattr(0, TCSAFLUSH, &tty0);
}

// Last resort when the terminal goes away or something crashes: unsaved text
// goes to <name>.cano-save. Uses only what a signal handler may.
static void rescue(void) {
    static char p[PATH_MAX];
    if (buf && modified()) {
        size_t n = name ? strlen(name) : 0;
        if (n + 16 < sizeof p) {
            if (n) memcpy(p, name, n); else { memcpy(p, "unnamed", 7); n = 7; }
            memcpy(p + n, ".cano-save", 11);
            int fd = -1;
            for (char d = '1'; fd < 0 && d <= '9'; d++) {
                fd = open(p, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
                if (fd < 0) { p[n + 10] = d; p[n + 11] = 0; }
            }
            if (fd >= 0) { wall(fd, buf, gs); wall(fd, buf + ge, bcap - ge); close(fd); }
        }
    }
    restore();
}

static void on_signal(int s) { if (s == SIGWINCH) resized = 1; else quitsig = s; }
static void on_crash(int s) { rescue(); raise(s); }     // SA_RESETHAND: the second one kills

static void enter(void) {
    struct termios t = tty0;
    cfmakeraw(&t);
    tcsetattr(0, TCSAFLUSH, &t);
    raw = 1;
    sputs(&out, ON);
    if (!console) sputs(&out, KEYS_ON);
}

static void term_init(void) {
    if (tcgetattr(0, &tty0) || !isatty(1)) die("stdin/stdout", "not a terminal");
    const char *term_ = getenv("TERM");
    console = term_ && !strcmp(term_, "linux");
    struct sigaction sa = { .sa_handler = on_signal };
    sigaction(SIGWINCH, &sa, NULL);
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGHUP, &sa, NULL);
    sa = (struct sigaction){ .sa_handler = on_crash, .sa_flags = SA_RESETHAND };
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    sigaction(SIGABRT, &sa, NULL);
    enter();
    if (!console) sputs(&out, "\033]11;?\033\\");      // which background does it have?
}

// ---- drawing ---------------------------------------------------------------

static int height, bar;             // rows of the terminal, of the menu above the text
static u32 keysup;                  // width of the keys beside the menu, 0: they are in the status line
static int rows, cols, gw;          // text rows, columns, gutter width
static u32 top, topk, left;         // topk: row of the line top that comes first
static int follow = 1;              // bring the cursor into view on the next draw
static uint64_t *rowh;
static struct { u32 l, k; u8 st; } *shown;  // what each row was drawn with: line, row of it, highlighter state
static int mapw;                    // width of the map with the space in front of it, 0: not on the screen
static u32 maptop, maplast;         // first row of it that is shown, last line of the text on the screen
static uint64_t *mapd;              // what each row of it was drawn with: line and mark, 0: nothing
#define MAPW 10
static struct cells { u32 l, st; u8 dots[MAPW], col[MAPW]; } *cells;    // 4 lines from l on, st: their states
static str row;
static str *pr;                     // prompt being typed
static const char *prlabel;

static u32 putcells(str *o, const char *s, u32 n, u32 max) {
    u32 used = 0;
    int w, odd;
    for (u32 i = 0, l; i < n; i += l) {
        l = clus(s + i, n - i, &w, &odd);
        if (odd) w = 1;
        if (used + (u32)w > max) break;
        if (odd) sputs(o, "?"); else sadd(o, s + i, l);
        used += (u32)w;
    }
    return used;
}

static u32 puttail(str *o, const char *s, u32 n, u32 max) {     // the end of it if it is too long
    static str t;
    t.n = 0;
    u32 w = putcells(&t, s, n, UINT32_MAX), l;
    int cw, odd;
    if (w <= max || !max) return putcells(o, s, n, max);
    for (; n && w >= max; s += l, n -= l) { l = clus(s, n, &cw, &odd); w -= odd ? 1 : (u32)cw; }
    sputs(o, "…");
    return 1 + putcells(o, s, n, max - 1);
}

static u32 width(const char *s) { static str t; t.n = 0; return putcells(&t, s, (u32)strlen(s), UINT32_MAX); }

static int selrange(u32 *a, u32 *b) {
    *a = sel && anchor < cur ? anchor : cur;
    *b = sel && anchor > cur ? anchor : cur;
    return *a != *b;
}

enum { SELECTED = 128, ODD, MATCH };
static u32 ground;                  // background of the text: a grey, 0: that of the terminal
static int hotsel;                  // what is selected is a hit

static u32 grey(u32 n) { return light ? 490 - n : n; }     // 235..255 from dark to bright

enum { PINK, HOT, BLUE, DIM };
static u32 tone(int t) { static const u8 all[][4] = { { 213, 214, 75, 245 }, { 163, 166, 26, 243 } }; return all[light][t]; }

static void style(const char *s) {
    sputs(&row, "\033[0");
    if (ground) fmt(&row, ";48;5;%u", grey(ground));
    fmt(&row, ";%sm", s);
}

static void ink(int t) { fmt(&row, "\033[38;5;%um", tone(t)); }

static u32 shade(u32 x, u32 w) {    // colour of column x in something of this width, from pink to cyan
    static const u8 ramp[][7] = { { 213, 177, 141, 105, 75, 81, 87 }, { 163, 127, 91, 57, 26, 25, 31 } };
    return ramp[light][x * 7 / w];
}

static void hue(u32 x, u32 w) { style("39"); fmt(&row, "\033[38;5;%um", shade(x, w)); }

static void pill(u32 c) { fmt(&row, "\033[0;1;48;5;%u;38;5;%um", c, light ? 231u : 232u); }    // text on a coloured ground. 16 is not black in every theme

static void set_attr(int a) {
    if (a == SELECTED) { if (hotsel) fmt(&row, "\033[0;1;38;5;%u;7m", tone(HOT)); else sputs(&row, "\033[0;7m"); }
    else if (a == ODD) style("31;7");
    else if (a == MATCH) { style("1"); ink(HOT); }
    else {
        style(sgr[a & 7]);
        if (a & PAIR) fmt(&row, "\033[1;48;5;%um", grey(241));
        if (a & BOLD) sputs(&row, "\033[1m");
        if (a & ITALIC) sputs(&row, "\033[3m");
        if (a & LINK) sputs(&row, "\033[4m");
    }
}

static void draw_text(const char *s, u32 n, const struct vrow *v, const u8 *c, u32 sa, u32 sb) {    // c: colours or NULL, sa..sb: selected
    u32 i = v->a, col = v->c0 + v->in, from = v->c0 + left, end = from + tw;
    int attr = 0;
    for (u32 x = 0; x < v->in; x++) sputs(&row, " ");
    while (i < v->e && col < end) {
        int w, odd = 0;
        u32 j = i;
        if (col >= from) {          // the usual case: a run of ASCII in one colour
            u32 stop = v->e - i < end - col ? v->e : i + (end - col);
            if (i < sa && sa < stop) stop = sa;
            if (i < sb && sb < stop) stop = sb;
            while (j < stop && s[j] >= 0x20 && s[j] < 0x7f && (j + 1 == n || !(s[j + 1] & 0x80)) && (!c || c[j] == c[i])) j++;
            if (j > i) {
                int now = i >= sa && i < sb ? SELECTED : c ? c[i] : DEF;
                if (now != attr) set_attr(attr = now);
                sadd(&row, s + i, j - i);
                col += j - i;
                i = j;
                continue;
            }
        }
        j = i + 1;
        if (s[i] == '\t') w = TABW - (int)(col % TABW);
        else j = i + clus(s + i, n - i, &w, &odd);
        if (col + (u32)w > from) {
            int now = i >= sa && i < sb ? SELECTED : odd ? ODD : c ? c[i] : DEF;
            if (now != attr) set_attr(attr = now);
            if (s[i] == '\t' || col < from || col + (u32)w > end) {
                for (u32 k = col < from ? from : col; k < col + (u32)w && k < end; k++) sadd(&row, " ", 1);
            } else if (odd) {
                if (w == 2) sadd(&row, (char[]){ '^', s[i] ^ 0x40 }, 2); else sputs(&row, "\ufffd");
            } else {
                sadd(&row, s + i, j - i);
                // Terminals disagree about long sequences: set the column ourselves.
                if (j - i > 3) fmt(&row, "\033[%uG", (u32)gw + col + (u32)w - from + 1);
            }
        }
        i = j;
        col += (u32)w;
    }
    if (i == n && n >= sa && n < sb && col >= from && col < end) sputs(&row, "\033[0;7m ");
}

static u8 *colours(u32 l, const char *s, u32 n) {
    static u8 *c;
    static u32 ccap;
    if (n >= ccap) c = grow(c, ccap = n + n / 2 + 256);
    int st = hl(s, n, *lst(l), c);
    if (hv == l && l + 1 < nlines()) known((u8)st);
    return c;
}

static void flush_row(int r) {
    uint64_t h = row.n, v;
    sadd(&row, "\0\0\0\0\0\0", 7);
    row.n -= 7;
    for (size_t i = 0; i < row.n; i += 8) {     // the last one reaches into the zeros
        memcpy(&v, row.p + i, 8);
        h = (h ^ v) * 0x9e3779b97f4a7c15u;
        h ^= h >> 32;
    }
    if (rowh[r] != h) {
        rowh[r] = h;
        fmt(&out, "\033[%u;1H\033[0m\033[%uX", (u32)r + 1, (u32)(r >= bar && r < bar + rows ? cols - mapw : cols));   // not the map
        sadd(&out, row.p, row.n);
    }
    row.n = 0;
}

static void set_map(int w) {
    if (w == mapw) return;
    mapw = w;
    d0 = 0;
    d1 = UINT32_MAX;
    memset(rowh, 0xff, sizeof *rowh * (size_t)height);  // 0 would be an empty row
    memset(mapd, 0, sizeof *mapd * (size_t)rows);
}

static void map_cells(struct cells *m, u32 n) {
    static const u8 bit[4][2] = { { 1, 8 }, { 2, 16 }, { 4, 32 }, { 64, 128 } };
    u32 votes[MAPW][8] = { 0 };     // the most frequent colour wins, plain text counts half
    u8 c[MAPW * 8 * 8];
    memset(m->dots, 0, MAPW);
    memset(m->col, DEF, MAPW);
    for (u32 y = 0; y < 4 && m->l + y < n; y++) {
        u32 a = lstart(m->l + y), k = lend(m->l + y) - a, col = 0;
        if (k > sizeof c) k = sizeof c;         // more than fits
        const char *s = span(a, a + k);
        if (lang) hl(s, k, *lst(m->l + y), c);
        for (u32 i = 0, j; i < k && col < MAPW * 8; i = j) {
            u32 x = col;
            j = adv(s, k, i, &col);
            if (s[i] == ' ' || s[i] == '\t') continue;
            for (; x < col && x < MAPW * 8; x++) {
                m->dots[x / 8] |= bit[y][x / 4 % 2];
                votes[x / 8][lang ? c[i] & 7 : DEF] += lang && c[i] & 7 ? 2 : 1;
            }
        }
    }
    for (u32 x = 0; x < MAPW; x++) for (u8 i = 0; i < 8; i++) if (votes[x][i] > votes[x][m->col[x]]) m->col[x] = i;
}

static void draw_map(u32 n) {
    u32 R = (u32)rows, all = (n + 3) / 4;
    maptop = all > R ? (u32)((uint64_t)(all - R) * (top < n - R ? top : n - R) / (n - R)) : 0;     // the end comes with the end
    for (u32 r = 0; r < R; r++) {
        u32 l = (maptop + r) * 4, st = 0;
        struct cells *m = &cells[(maptop + r) % R];
        for (u32 i = 0; lang && i < 4 && l + i < n; i++) { states(l + i); st |= (u32)*lst(l + i) << 8 * i; }
        int on = l + 3 >= top && l <= maplast, was = -1;
        uint64_t as = ((uint64_t)l << 1 | (u32)on) + 1;
        if (m->l != l || m->st != st || (l + 3 >= d0 && l <= d1)) {
            struct cells old = *m;
            m->l = l;
            m->st = st;
            map_cells(m, n);
            if (memcmp(&old, m, sizeof old)) mapd[r] = 0;
        }
        if (mapd[r] == as) continue;
        mapd[r] = as;
        fmt(&out, "\033[%u;%uH\033[0m ", r + 1 + (u32)bar, (u32)(cols - mapw) + 1);
        if (on) fmt(&out, "\033[48;5;%um", grey(238));
        for (u32 x = 0; x < MAPW; x++) {
            u8 d = m->dots[x], c = m->col[x];
            if (d && c != was) {
                if (c > COM) fmt(&out, "\033[%sm", sgr[c]);
                else fmt(&out, "\033[38;5;%um", grey(c == DEF ? on ? 252 : 245 : on ? 246 : 240));
            }
            if (d) { was = c; sadd(&out, (char[]){ '\xe2', (char)(0xa0 | d >> 6), (char)(0x80 | (d & 63)) }, 3); }
            else sputs(&out, " ");
        }
    }
}

static u32 put_keys(u32 x, u32 room) {      // at the right end of the room, which begins in column x
    // All keys are always shown, the last ones only in code. If there is little room, the last labels go first;
    // 0: not even the keys fit. ^O for a link comes in front, so that the others stay where they are.
    static const char *const keys[][2] = {
        { "^O", " Open" }, { "^S", " Save" }, { "^Q", " Quit" }, { "^F", " Find" }, { "^P", " Go to" }, { "^Z", " Undo" }, { "^Y", " Redo" },
        { "^X", " Cut" }, { "^C", " Copy" }, { "^V", " Paste" }, { "^W", " Wrap" }, { "^O", " Definition" }, { "^U", " Usages" }, { "^␣", " Complete" },
    };
    enum { KEYS = sizeof keys / sizeof *keys };
    u32 n = KEYS - 3, need = 2 + 3 * (n - 1), spare = lang && lang->fl & MD ? 3 : 0, k = 1, l;
    if (need > room) return 0;
    if (code() && need + 9 <= room) { n = KEYS; need += 9; }
    for (; k < n && need + spare + (l = (u32)strlen(keys[k][1])) <= room; k++) need += l;
    int open = need + 3 <= room && cur_link(), full = need + 8 <= room;
    if (open) need += full ? 8 : 3;
    for (u32 i = need; i <= room; i++, x++) sputs(&row, " ");
    for (u32 i = !open; i < n; i++) {
        const char *label = (i ? i < k : full) ? keys[i][1] : "";
        sputs(&row, " ");
        ground = 240;
        hue(x + 1, (u32)cols);
        sputs(&row, kitty && keys[i][0][1] == 'P' ? "⇧⇧" : keys[i][0]);
        ground = 236;
        style("39");
        ink(DIM);
        sputs(&row, label);
        x += 3 + (u32)strlen(label);
    }
    sputs(&row, " ");
    return room;
}

static u32 draw_status(u32 cl) {
    enum { METER = 14 };                // cells that show how far down the cursor is, 2 per colour
    u32 w = 0, W = (u32)cols, curx = 0;
    ground = 236;
    pill(tone(PINK));
    if (W > 1) { sputs(&row, " "); w = 1; }
    if (pr) {
        w += putcells(&row, prlabel, (u32)strlen(prlabel), W - w);
        style("39");
        if (w < W) { sputs(&row, " "); w++; }
        w += puttail(&row, pr->p, (u32)pr->n, W > w ? W - w - 1 : 0);
        curx = w + 1;
        if (msg[0] && w + width(msg) + 4 < W) { sputs(&row, "   "); ink(DIM); w += 3 + putcells(&row, msg, (u32)strlen(msg), W); }
    } else {
        static str right;
        const char *nm = name ? name : "[New]";
        u32 n = nlines(), keys = 0;
        if (width(nm) > W / 3 && strrchr(nm, '/')) nm = strrchr(nm, '/') + 1;
        right.n = 0;
        fmt(&right, " Line %u/%u ", n, n);      // widest, so that the labels stay put
        u32 rw = (u32)right.n;
        w += putcells(&row, nm, (u32)strlen(nm), W > 5 ? W - 5 : 0);
        if (w < W) { sputs(&row, " "); w++; }
        style("39");
        u32 room = W > w + rw + 3 ? W - w - rw - 3 : 0;
        if (modified()) { ink(HOT); sputs(&row, console ? " *" : " ●"); w += 2; }
        style("39");
        if (msg[0]) {
            sputs(&row, "  ");
            ink(HOT);
            w += 2 + putcells(&row, msg, (u32)strlen(msg), W > w + 2 ? W - w - 2 : 0);
        } else if (!bar || !keysup) w += keys = put_keys(w, room);
        right.n = 0;
        fmt(&right, " Line %u/%u ", cl + 1, n);
        rw = (u32)right.n;
        style("39");
        if (w + rw + 1 <= W) {
            u32 m = !keys && w + rw + METER + 3 <= W ? METER : 0, at = n > 1 ? 1 + (u32)((size_t)cl * (METER - 1) / (n - 1)) : METER;
            for (; w + rw + m + !!m < W; w++) sputs(&row, " ");
            for (u32 i = 0; i < m; i++) {
                if (i == at) fmt(&row, "\033[38;5;%um", grey(241)); else if (i < at && i % 2 == 0) hue(i, METER);
                sputs(&row, console ? "─" : "━");
            }
            style("39");
            if (m) sputs(&row, " ");
            pill(shade(6, 7));
            sadd(&row, right.p, right.n);
            style("39");
            w = W;
        }
    }
    for (; w < W; w++) sputs(&row, " ");
    ground = 0;
    return curx;
}

static const char *corner(int which, int right) {       // which: 0 top, 1 between, 2 bottom
    static const char *const all[][3] = { { "╭", "├", "╰" }, { "╮", "┤", "╯" }, { "┌", "├", "└" }, { "┐", "┤", "┘" } };
    return all[2 * console + right][which];
}

static void put_line(u32 x, u32 end, u32 w) {
    for (u32 was = 7; x < end; x++) {
        if (x * 7 / w != was) hue(x, w);
        was = x * 7 / w;
        sputs(&row, "─");
    }
}

static void side(u32 x, int thick) {
    fmt(&row, "\033[%uG", x + 1);
    hue(x, (u32)cols);
    sputs(&row, thick ? "┃" : "│");
}

static void box_edge(u32 x, u32 w, int which) {
    fmt(&row, "\033[%uG", x + 1);
    hue(0, w);
    sputs(&row, corner(which, 0));
    put_line(1, w - 1, w);
    hue(w - 1, w);
    sputs(&row, corner(which, 1));
}

static void box_begin(u32 x, u32 w, int on) {      // a row of a box up to the text, on: selected
    fmt(&row, "\033[%uG", x + 1);
    hue(0, w);
    sputs(&row, "│");
    ground = on ? 237 : 0;
    style("39");
    ink(PINK);
    sputs(&row, on ? "▌\033[39m" : " \033[39m");
    ground = 0;
}

static void box_end(u32 w, int thick) { hue(w - 1, w); sputs(&row, thick ? "┃" : "│"); }

#define C(x) ((x) & 31)

// The menu has nothing that has no key, it is there to find it. & is in front of the letter that chooses.
enum { FILE_, EDIT, SEARCH, CODE, VIEW, MENUS, ENTRIES = 7 };
static const struct entry { const char *name, *key; int k; } menus[MENUS][ENTRIES] = {      // the first one is the title
    { { "&File", "", 0 }, { "&Save", "^S", C('s') }, { "&Quit", "^Q", C('q') } },
    { { "&Edit", "", 0 }, { "&Undo", "^Z", C('z') }, { "&Redo", "^Y", C('y') }, { "Cu&t", "^X", C('x') }, { "&Copy", "^C", C('c') }, { "&Paste", "^V", C('v') }, { "Select &all", "^A", C('a') } },
    { { "&Search", "", 0 }, { "&Find", "^F", C('f') }, { "Go to &line", "^G", C('g') }, { "&Go to everything", "^P", C('p') }, { "F&ollow link", "^O", C('o') } },
    { { "&Code", "", 0 }, { "&Definition", "^O", C('o') }, { "&Usages", "^U", C('u') }, { "&Complete", "^␣", C(' ') } },
    { { "&View", "", 0 }, { "&Wrap long lines", "^W", C('w') } },
};
static int menu = -1, entry;        // the open one and what is selected in it

static int offered(int m, int i) {
    const struct entry *e = &menus[m][i];
    return i < ENTRIES && e->name && (m == CODE ? code() : e->k != C('o') || (lang && lang->fl & MD));
}

static u32 title_at(int m) { u32 x = 0; while (m--) if (offered(m, 0)) x += (u32)strlen(menus[m][0].name) + 1; return x; }

static void put_label(const char *s, u32 c) {       // c: colour of the letter that chooses, 0: that of the others
    for (; *s; s++) {
        int key = *s == '&';
        s += key;
        if (key) sputs(&row, "\033[4m");
        if (key && c) fmt(&row, "\033[38;5;%um", c);
        sadd(&row, s, 1);
        if (key) sputs(&row, c ? "\033[24;39m" : "\033[24m");
    }
}

static void draw_bar(void) {
    ground = 236;
    for (int m = 0; m < MENUS; m++) {
        if (!offered(m, 0)) continue;
        u32 c = shade(title_at(m), (u32)cols);
        if (m == menu) pill(c); else style("39");
        sputs(&row, " ");
        put_label(menus[m][0].name, m == menu ? 0 : c);
        sputs(&row, " ");
    }
    style("39");
    u32 x = title_at(MENUS);
    x += keysup = x < (u32)cols ? put_keys(x, (u32)cols - x) : 0;
    for (; x < (u32)cols; x++) sputs(&row, " ");
    ground = 0;
}

static u32 entries(int m) { u32 n = 0; for (int i = 1; i < ENTRIES; i++) n += (u32)offered(m, i); return n; }

static int nth_entry(u32 r) {       // of the open menu, 0: there is none
    for (int i = 1; i < ENTRIES; i++) if (offered(menu, i) && !r--) return i;
    return 0;
}

static u32 menu_box(u32 *x) {       // width of the open menu with its frame and where it begins
    u32 w = 0, l;
    for (int i = 1; i < ENTRIES; i++) if (offered(menu, i) && (l = (u32)strlen(menus[menu][i].name)) > w) w = l;
    w += 10;
    *x = title_at(menu);
    if (*x + w > (u32)(cols - mapw)) *x = (u32)(cols - mapw) - w;
    return w;
}

static void draw_entry(u32 r) {     // or the edge above or below them
    u32 x, w = menu_box(&x);
    int i = r ? nth_entry(r - 1) : 0;
    const struct entry *e = &menus[menu][i];
    if (!i) { box_edge(x, w, r ? 2 : 0); return; }
    box_begin(x, w, i == entry);
    fmt(&row, "%s ", e->k != C('w') || !wrap ? " " : console ? "x" : "✓");
    put_label(e->name, tone(PINK));
    for (u32 n = (u32)strlen(e->name) + 7; n < w; n++) sputs(&row, " ");
    ink(DIM);
    fmt(&row, "%s ", e->key);
    box_end(w, 0);
}

static int listing;                 // ^P: hits instead of the text
static void draw_hits(void);

static u32 pair[2];                 // the bracket at the cursor and the one that belongs to it, equal: there are none

static void find_pair(u32 cl) {     // looks only at what is on the screen
    static const char all[] = "()[]{}";
    u32 p = cur, n = nlines(), end = top + (u32)rows, a = lstart(cl), sa, sb;
    const char *b = NULL;
    pair[0] = pair[1] = 0;
    if (!lang || selrange(&sa, &sb)) return;
    if (p < len()) b = strchr(all, at(p));
    if ((!b || !*b) && p > a) b = strchr(all, at(--p));     // else the one in front of the cursor
    if (!b || !*b) return;
    char open = *b, shut = all[(b - all) ^ 1];
    int back_ = (b - all) & 1, depth = 0, quoted = -1;
    for (u32 l = cl; l >= top && l < n && l <= end; l += back_ ? UINT32_MAX : 1) {
        states(l);
        a = lstart(l);
        u32 ln = lend(l) - a;
        const char *s = span(a, a + ln);
        const u8 *c = colours(l, s, ln);
        for (u32 i = l == cl ? p - a : back_ ? ln - 1 : 0; i < ln; i += back_ ? UINT32_MAX : 1) {
            if (s[i] != open && s[i] != shut) continue;
            int q = (c[i] & 7) == COM || (c[i] & 7) == STR;
            if (quoted < 0) quoted = q;
            if (q != quoted) continue;
            depth += s[i] == open ? 1 : -1;
            if (!depth) { pair[0] = p; pair[1] = a + i; return; }
        }
        if (quoted) return;
    }
}

#define POPN 100
static struct { u32 from, n, pick, top, row, rows, x, w; int moved, asked, box; u32 id[POPN]; } pop;   // completion: what fits, n = 0: not on the screen. box: is there room for a frame around it?
static void draw_name(u32 r);

static void draw(void) {
    static u32 ptop, ptopk, pleft, pcl, pmate;      // as drawn last time
    static int pgw, pmarked;
    int all = resized;
    if (resized) {
        struct winsize ws;
        resized = 0;
        if (ioctl(1, TIOCGWINSZ, &ws) || !ws.ws_col || !ws.ws_row) ws = (struct winsize){ .ws_row = 24, .ws_col = 80 };
        height = ws.ws_row > 1 ? ws.ws_row : 2;
        cols = ws.ws_col;
        rowh = grow(rowh, sizeof *rowh * (size_t)height);
        shown = grow(shown, sizeof *shown * (size_t)height);
        mapd = grow(mapd, sizeof *mapd * (size_t)height);
        cells = grow(cells, sizeof *cells * (size_t)height);
        d0 = 0;
        d1 = UINT32_MAX;
        memset(rowh, 0, sizeof *rowh * (size_t)height);
        memset(mapd, 0, sizeof *mapd * (size_t)height);
        sputs(&out, "\033[2J");
    }
    int above_ = !listing && height >= ENTRIES + 3 && cols >= 40;
    if (above_ != bar) {                // all rows move
        bar = above_;
        all = 1;
        d0 = 0;
        d1 = UINT32_MAX;
        memset(rowh, 0xff, sizeof *rowh * (size_t)height);
        memset(mapd, 0, sizeof *mapd * (size_t)height);
    }
    rows = height - 1 - bar;
    if (listing) { set_map(0); draw_hits(); return; }
    u32 n = nlines(), cl = lineof(cur), cc = colat(cl, cur), sa, sb;
    gw = 4;
    for (u32 v = n; v >= 1000; v /= 10) gw++;
    if (cols < 30) gw = 0;
    set_map(!console && cols >= 30 ? MAPW + 1 : 0);
    u32 W = tw = (u32)(cols - gw - mapw), R = (u32)rows;
    struct vrow cv = row_at(cl, UINT32_MAX, cur);
    topk = top < n ? row_at(top, topk, UINT32_MAX).k : 0;      // the line may have become shorter
    if (wrap) left = 0;
    if (follow) {
        int above = cl < top || (cl == top && cv.k < topk);
        u32 d = above ? apart(cl, cv.k, top, topk, R) : apart(top, topk, cl, cv.k, R + 2);
        if (above || d >= R) {
            int near = above ? d <= 2 : d < R + 2;
            top = cl;
            topk = cv.k;
            move_rows(&top, &topk, !near ? -(long)(R / 2) : above ? 0 : 1 - (long)R);
        }
    }
    if (follow && !wrap) {
        if (cc < left) left = cc > W / 4 ? cc - W / 4 : 0;
        if (cc >= left + W) left = cc - W + 1 + W / 4;
        if (left && cc < W) left = 0;
    }
    if (top >= n) { top = n - 1; topk = 0; }
    int marked = selrange(&sa, &sb);
    sputs(&out, "\033[?2026h\033[?25l");
    int fwd = top > ptop || (top == ptop && topk > ptopk);
    u32 by = fwd ? apart(ptop, ptopk, top, topk, R) : apart(top, topk, ptop, ptopk, R);
    if (by && by < R && !all && left == pleft && gw == pgw) {       // let the terminal move the rows that stay
        u32 keep = R - by, from = fwd ? by : 0, to = by - from;
        fmt(&out, "\033[0m\033[%u;%ur\033[%u;1H\033[%u%s\033[r", (u32)bar + 1, (u32)bar + R, (u32)bar + 1, by, from ? "M" : "L");
        memmove(rowh + bar + to, rowh + bar + from, keep * sizeof *rowh);
        memmove(mapd + to, mapd + from, keep * sizeof *mapd);
        memmove(shown + to, shown + from, keep * sizeof *shown);
        memset(rowh + bar + (from ? keep : 0), 0, by * sizeof *rowh);
        memset(mapd + (from ? keep : 0), 0, by * sizeof *mapd);
        memset(shown + (from ? keep : 0), 0xff, by * sizeof *shown);        // no line, so they are drawn
    }
    int same = left == pleft && gw == pgw && !marked && !pmarked;
    find_pair(cl);
    u32 mate = pair[0] != pair[1] ? lineof(pair[1]) : cl;
    u32 cy = R;                         // row of the cursor
    pop.rows = 0;
    pop.box = 0;
    if (pop.n) {                        // below the cursor or above it, where there is more room
        u32 y = apart(top, topk, cl, cv.k, R), below = y < R ? R - y - 1 : 0, c = colat(cl, pop.from), h = pop.n < 8 ? pop.n : 8;
        int up = h + 2 > below && y > below;
        u32 room = up ? y : below, box = room > 3 && W > 8;
        pop.box = (int)box;
        room -= 2 * box;
        pop.rows = h < room ? h : room;
        pop.row = up ? y - pop.rows - box : y + 1 + box;
        if (pop.w > W - 2 * box) pop.w = W - 2 * box;
        c = c > cv.c0 + left + 1 ? c - cv.c0 - left - 1 : 0;
        if (c < box) c = box;
        pop.x = (u32)gw + (c + pop.w + box > W ? W - pop.w - box : c);
        if (pop.pick < pop.top) pop.top = pop.pick;
        if (pop.pick >= pop.top + pop.rows) pop.top = pop.pick - pop.rows + 1;
        if (pop.top + pop.rows > pop.n) pop.top = pop.n - pop.rows;
    }
    if (bar) { draw_bar(); flush_row(0); }
    u32 drop = menu < 0 ? 0 : entries(menu) + 2;
    for (u32 l = top, r = 0; r < R; l++) {
        int stay = same && (l < d0 || l > d1) && l != cl && l != pcl && l != mate && l != pmate;
        u32 a = 0, ln = 0;
        u8 st = 0;
        u8 *c = NULL;
        const char *s = NULL;
        struct vrow v = { .l = l };
        if (l < n) {
            maplast = l;
            if (lang) { states(l); st = *lst(l); }
            v = row_at(l, l == top ? topk : 0, UINT32_MAX);
            a = lstart(l);
            ln = lend(l) - a;
            s = span(a, a + ln);
        }
        for (;;) {
            if (l == cl && v.k == cv.k) cy = r;
            u32 at = r + (u32)pop.box - pop.row;        // row of the box
            int over = (pop.rows && at < pop.rows + 2 * (u32)pop.box) || r < drop;
            if (!stay || over || shown[r].l != l || shown[r].k != v.k || shown[r].st != st) {
                shown[r].l = l; shown[r].k = v.k; shown[r].st = st;
                if (l < n) {
                    if (l == cl && !marked && !console) {
                        ground = 235;
                        style("39");
                        fmt(&row, "\033[%uX", (u32)gw + W);
                    }
                    if (gw && !v.k) {
                        if (l == cl) sputs(&row, "\033[1m");
                        fmt(&row, "\033[38;5;%um%*u ", l == cl ? tone(HOT) : grey(240), (u32)gw - 1, l + 1);
                        style("39");
                    } else for (int i = 0; i < gw; i++) sputs(&row, " ");
                    if (lang && !c) {
                        c = colours(l, s, ln);
                        for (int i = 0; i < 2 && pair[0] != pair[1]; i++) if (pair[i] >= a && pair[i] < a + ln) c[pair[i] - a] |= PAIR;
                    }
                    draw_text(s, ln, &v, c, sa > a ? sa - a : 0, sb > a ? sb - a : 0);
                    ground = 0;
                }
                if (r < drop) draw_entry(r); else if (over) draw_name(at);
                if (over) shown[r].l = UINT32_MAX;      // draw it again next time
                flush_row(bar + (int)r);
            }
            if (++r == R || v.e == ln) break;
            next_row(s, ln, &v);
        }
    }
    if (mapw) draw_map(n);
    ptop = top; ptopk = topk; pleft = left; pcl = cl; pmate = mate; pgw = gw; pmarked = marked;
    d0 = UINT32_MAX;
    d1 = 0;
    u32 px = draw_status(cl);
    flush_row(bar + rows);
    if (pr) fmt(&out, "\033[0m\033[%u;%uH\033[?25h", (u32)bar + R + 1, px);
    else if (menu < 0 && cy < R && cc >= left && (wrap || cc < left + W)) {
        u32 cx = cc - cv.c0 - left;     // behind a blank in the last column it stays on that
        fmt(&out, "\033[0m\033[%u;%uH\033[?25h", (u32)bar + cy + 1, (u32)gw + (cx < W ? cx : W - 1) + 1);
    }
    sputs(&out, "\033[?2026l");
    wall(1, out.p, out.n);
    out.n = 0;
}

static void title(void) {
    const char *b = name && strrchr(name, '/') ? strrchr(name, '/') + 1 : name ? name : "cano";
    sputs(&out, "\033]2;");
    putcells(&out, b, (u32)strlen(b), 200);
    sputs(&out, "\033\\");
}

// ---- keys ------------------------------------------------------------------

enum {
    K_NONE = 0x200000, K_MORE, K_TEXT, K_PASTE, K_MOUSE, K_ESC, K_UP, K_DOWN, K_RIGHT, K_LEFT,
    K_HOME, K_END, K_PGUP, K_PGDN, K_DEL, K_BTAB, K_F10,
    SHIFT = 1 << 24, ALT = 1 << 25, CTRL = 1 << 26,
};

static str in;
static size_t ipos, scanned;        // scanned: how far a missing terminator was looked for
static char *kt;                    // K_TEXT, K_PASTE
static u32 kn;
static int mb, mx, my, mup;         // K_MOUSE

// Appends input. 0: nothing within ms.
static int fill(int ms) {
    for (int blind = ms < 0; ; blind = 0) {     // read() waits by itself unless the terminal is set to O_NONBLOCK
        if (quitsig) { rescue(); _exit(1); }
        int r = blind ? 1 : poll(&(struct pollfd){ 0, POLLIN, 0 }, 1, ms);
        if (r < 0 && errno == EINTR) { if (resized) return 1; continue; }
        if (r == 0) return 0;
        if (in.cap - in.n < 16384) { in.cap = in.cap * 2 + 32768; in.p = grow(in.p, in.cap); }
        ssize_t n = read(0, in.p + in.n, in.cap - in.n);
        if (n < 0 && errno == EINTR && resized) return 1;
        if (n < 0 && (errno == EINTR || errno == EAGAIN)) continue;
        if (n <= 0) { rescue(); _exit(1); }
        in.n += (size_t)n;
        return 1;
    }
}

static long long now_ms(void);
static long long tap0;              // when Shift went down, 0: another key came since

static int kitty_key(int v[4][3]) { // key:shifted:base ; modifiers:event ; text
    static const int pad[] = { K_LEFT, K_RIGHT, K_UP, K_DOWN, K_PGUP, K_PGDN, K_HOME, K_END, K_NONE, K_DEL };
    static char text[16];
    static int taps;
    int c = v[0][0], m = v[1][0] ? v[1][0] - 1 : 0, up = v[1][1] == 3;
    if (c == 57441 || c == 57447) {         // Shift: twice within 600 ms and nothing else is ^P
        long long t = now_ms();
        if (v[1][1] == 2) return K_NONE;    // held down
        if (t - tap0 > 600) { taps = 0; tap0 = up ? 0 : t; return K_NONE; }
        if (!up || ++taps < 2) return K_NONE;
        tap0 = 0;
        return C('p');
    }
    if (up) return K_NONE;
    tap0 = 0;
    if (m & 8) return K_NONE;               // Super
    if (c == 27) return K_ESC;
    if (c == 13 || c == 57414) return '\r';
    if (c == 9) return m & 1 ? K_BTAB : '\t';
    if (c == 127) return m & 4 ? C('h') : 0x7f;
    if (c >= 57417 && c <= 57426) return pad[c - 57417] | (m & 1 ? SHIFT : 0) | (m & 4 ? CTRL : 0);
    if (m & 4 && !(m & 2)) {
        if (c > 127) c = v[0][2];           // the same key on a Latin layout
        return (c >= 'a' && c <= 'z') || c == ' ' ? C(c) : K_NONE;
    }
    if (m & 2 && c > 127) c = v[0][2];
    if (m & 6) return m & 4 || c <= 32 || c > 126 ? K_NONE : ALT | c;
    if (!v[2][0] && c >= 32 && (c < 57344 || c > 63743)) v[2][0] = m & 1 && v[0][1] ? v[0][1] : c;
    kt = text;
    kn = 0;
    for (int i = 0; i < 3 && v[2][i] >= 32; i++) {
        u32 x = (u32)v[2][i];
        if (x < 0x80) text[kn++] = (char)x;
        else {
            int more = x < 0x800 ? 1 : x < 0x10000 ? 2 : 3;
            text[kn++] = (char)(0xff00 >> (more + 1) | x >> 6 * more);
            while (more--) text[kn++] = (char)(0x80 | (x >> 6 * more & 63));
        }
    }
    return kn ? K_TEXT : K_NONE;
}

static int parse(void) {
    char *p = in.p + ipos;
    size_t n = in.n - ipos;
    u8 c = (u8)p[0];
    if (c == 0x7f || (c < 0x20 && c != 0x1b)) { ipos++; return c; }
    if (c != 0x1b) {                // a run of text, up to the last complete character
        size_t i = 0;
        while (i < n && (u8)p[i] >= 0x20 && p[i] != 0x7f) {
            u32 l, cp = decode(p + i, n - i > 4 ? 4 : (u32)(n - i), &l);
            if (cp == BADCP) {
                if (n - i < 4 && (u8)p[i] >= 0xc2) break;
                if (i) break;
                ipos++;             // not UTF-8, cannot come from a keyboard
                return K_NONE;
            }
            i += l;
        }
        if (!i) return K_MORE;
        kt = p;
        kn = (u32)i;
        ipos += i;
        return K_TEXT;
    }
    if (n < 2) return K_MORE;
    if (p[1] == 'O') {
        if (n < 3) return K_MORE;
        ipos += 3;
        switch (p[2]) {
        case 'A': return K_UP; case 'B': return K_DOWN; case 'C': return K_RIGHT; case 'D': return K_LEFT;
        case 'H': return K_HOME; case 'F': return K_END;
        }
        return K_NONE;
    }
    int colour = !memcmp(p, "\033]11;", n < 5 ? n : 5);
    if (colour || !memcmp(p, "\033]52;", n < 5 ? n : 5)) {      // or the clipboard, but too late. Alt+] begins like that
        size_t i = scanned > 2 ? scanned : 2;
        while (i < n && p[i] != 7 && !(p[i] == 0x1b && i + 1 < n && p[i + 1] == '\\')) i++;
        if (i == n) { scanned = n - 1; return K_MORE; }
        const char *x = colour ? memmem(p, i, "rgb:", 4) : NULL;       // rgb:ffff/ffff/ffff
        if (x) {
            int sum = 0, was = light;
            x += 3;
            for (int k = 0; k < 3 && x && p + i - x > 2; k++, x = memchr(x + 1, '/', (size_t)(p + i - x - 1)))
                sum += (k == 1 ? 5 : k ? 1 : 2) * (((x[1] & 15) + (x[1] > '9' ? 9 : 0)) * 16 + (x[2] & 15) + (x[2] > '9' ? 9 : 0));
            light = sum > 1020;
            if (light != was) resized = 1;      // draw everything again
        }
        ipos += i + (p[i] == 7 ? 1 : 2);
        return K_NONE;
    }
    if (p[1] != '[') { ipos += p[1] == 0x1b ? 1 : 2; return p[1] == 0x1b ? K_ESC : ALT | (u8)p[1]; }
    if (n > 2 && p[2] == '[') {     // function keys of the Linux console, ESC [ [ A
        if (n < 4) return K_MORE;
        ipos += 4;
        return K_NONE;
    }
    size_t i = 2;
    int v[4][3] = { 0 }, k = 0, j = 0, mouse = n > 2 && p[2] == '<';     // a:b:c;a:b:c;...
    for (; i < n && !((u8)p[i] >= 0x40 && (u8)p[i] <= 0x7e); i++) {
        if (p[i] == ';') { k += k < 3; j = 0; }
        else if (p[i] == ':') j++;
        else if (p[i] >= '0' && p[i] <= '9' && j < 3 && v[k][j] < 200000) v[k][j] = v[k][j] * 10 + p[i] - '0';
    }
    if (i == n) return K_MORE;
    char f = p[i++];
    if (f == '~' && v[0][0] == 200) {
        size_t from = scanned > i ? scanned : i;
        char *e = memmem(p + from, n - from, "\033[201~", 6);
        kt = p + i;
        if (!e) { scanned = n - i > 6 ? n - 6 : i; kn = (u32)(n - i); return K_MORE; }
        kn = (u32)(e - kt);
        ipos += (size_t)(e - p) + 6;
        return K_PASTE;
    }
    ipos += i;
    if (f == 'u') {
        if (p[2] != '?') return kitty_key(v);
        kitty = v[0][0] >> 3 & 1;
        return K_NONE;
    }
    tap0 = 0;
    if (mouse) {
        mb = v[0][0]; mx = v[1][0]; my = v[2][0]; mup = f == 'm';
        return K_MOUSE;
    }
    if (v[1][1] == 3) return K_NONE;        // released
    int m = v[1][0] ? v[1][0] - 1 : 0, r = K_NONE;
    switch (f) {
    case 'A': r = K_UP; break;
    case 'B': r = K_DOWN; break;
    case 'C': r = K_RIGHT; break;
    case 'D': r = K_LEFT; break;
    case 'H': r = K_HOME; break;
    case 'F': r = K_END; break;
    case 'Z': return K_BTAB;
    case '~':
        switch (v[0][0]) {
        case 1: case 7: r = K_HOME; break;
        case 4: case 8: r = K_END; break;
        case 3: r = K_DEL; break;
        case 5: r = K_PGUP; break;
        case 6: r = K_PGDN; break;
        case 21: return K_F10;
        case 24: return m & 1 ? C('u') : C('o');    // F12
        }
    }
    return r == K_NONE ? r : r | (m & 1 ? SHIFT : 0) | (m & 2 ? ALT : 0) | (m & 4 ? CTRL : 0);
}

static int (*idle)(void);           // work for a few ms while no key comes, 0: done

// Next key. Draws whenever there is nothing left to process.
static int key(void) {
    static int drawn;               // since the last key that was not ignored
    for (;;) {
        if (ipos == in.n) {
            in.n = ipos = 0;
            for (int more = !drawn || resized || idle; more && (resized || !poll(&(struct pollfd){ 0, POLLIN, 0 }, 1, 0)); draw(), drawn = 1) more = idle && idle();
            fill(-1);
            continue;
        }
        int was = kitty, k = parse();
        if (k != K_MORE) scanned = 0;
        drawn &= k == K_NONE && kitty == was;
        if (k == K_NONE) continue;
        if (k != K_MORE) return k;
        size_t had = in.n;
        int esc = had - ipos == 1;
        if (fill(esc ? 30 : 1000) || in.n > had) continue;
        int paste = in.n - ipos > 6 && !memcmp(in.p + ipos, "\033[200~", 6);
        ipos = in.n;
        scanned = 0;
        return esc ? K_ESC : paste ? K_PASTE : K_NONE;
    }
}

static int prkey(int k) {           // edit the prompt text, 1: changed
    if (k == K_TEXT || k == K_PASTE) {
        u32 n = 0;
        while (n < kn && (u8)kt[n] >= 0x20) n++;
        sadd(pr, kt, n);
        return n > 0;
    }
    if ((k == 0x7f || k == 8) && pr->n) {
        size_t i = pr->n - 1;
        while (k != 8 && i && ((u8)pr->p[i] & 0xc0) == 0x80) i--;
        pr->n = k == 8 ? 0 : i;
        return 1;
    }
    return 0;
}

static int prompt(const char *label, str *s) {
    int ok = 0;
    prlabel = label;
    pr = s;
    msg = "";
    for (int k; (k = key()) != K_ESC && k != C('q') && k != C('c'); ) {
        if (k == '\r' || k == '\n') { ok = 1; break; }
        prkey(k);
    }
    pr = NULL;
    return ok;
}

static int ask(const char *q) {
    static str none;
    prlabel = q;
    pr = &none;
    msg = "";
    int r = 0;
    while (!r) {
        int k = key();
        if (k == K_ESC || k == C('q') || k == C('c')) r = 27;
        if (k == K_TEXT) r = kt[0] | 32;
        if (r && r != 27 && r != 'y' && r != 'n') r = 0;
    }
    pr = NULL;
    return r;
}

// ---- clipboard -------------------------------------------------------------

static str clip;
static int clipline;                // whole line, pasted above the current one
static int osc = 1;                 // terminal answers: 1 maybe, 2 yes, 0 no

static void set_clip(u32 a, u32 b) {
    static const char d[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    clip.n = 0;
    sadd(&clip, span(a, b), b - a);
    if (clip.n > (32u << 20)) { say("Too big for the clipboard, copied inside the editor only"); osc = 0; return; }
    str o = { 0 };
    sputs(&o, "\033]52;c;");
    const u8 *s = (const u8 *)clip.p;
    for (size_t i = 0; i < clip.n; i += 3) {
        size_t k = clip.n - i;
        u32 v = (u32)s[i] << 16 | (k > 1 ? (u32)s[i + 1] << 8 : 0) | (k > 2 ? s[i + 2] : 0);
        char q[4] = { d[v >> 18], d[v >> 12 & 63], k > 1 ? d[v >> 6 & 63] : '=', k > 2 ? d[v & 63] : '=' };
        sadd(&o, q, 4);
    }
    sputs(&o, "\033\\");
    wall(1, o.p, o.n);
    free(o.p);
}

static u32 fix_newlines(char *p, u32 n) {
    u32 w = 0;
    for (u32 i = 0; i < n; i++) {
        if (p[i] == '\r') { p[w++] = '\n'; if (i + 1 < n && p[i + 1] == '\n') i++; }
        else p[w++] = p[i];
    }
    return w;
}

static long long now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000LL + t.tv_nsec / 1000000;
}

// Asks the terminal; without an answer clip stays what was copied in here.
static void get_clip(void) {
    if (!osc) return;
    wall(1, "\033]52;c;?\033\\", 10);
    long long until = now_ms() + (osc == 2 ? 2000 : 500);
    size_t from = ipos;
    char *s = NULL;
    for (;;) {
        if (!s && in.n - from >= 5 && !(s = memmem(in.p + from, in.n - from, "\033]52;", 5))) from = in.n - 4;
        if (s) {
            size_t a = (size_t)(s - in.p), i = from > a + 5 ? from : a + 5;
            while (i < in.n && in.p[i] != 7 && in.p[i] != 0x1b) i++;
            if (i < in.n && (in.p[i] == 7 || i + 1 < in.n)) {
                str got = { 0 };
                char *b = memchr(s + 5, ';', i - a - 5);
                u32 v = 0;
                int bits = 0;
                for (b = b ? b + 1 : in.p + i; b < in.p + i; b++) {
                    int x = *b >= 'A' && *b <= 'Z' ? *b - 'A' : *b >= 'a' && *b <= 'z' ? *b - 'a' + 26
                          : *b >= '0' && *b <= '9' ? *b - '0' + 52 : *b == '+' ? 62 : *b == '/' ? 63 : -1;
                    if (x < 0) continue;
                    v = v << 6 | (u32)x;
                    if ((bits += 6) >= 8) { bits -= 8; char ch = (char)(v >> bits); sadd(&got, &ch, 1); }
                }
                size_t e = i + (in.p[i] == 7 ? 1 : 2);
                memmove(in.p + a, in.p + e, in.n - e);
                in.n -= e - a;
                got.n = fix_newlines(got.p, (u32)got.n);
                if (got.n && (got.n != clip.n || memcmp(got.p, clip.p, got.n))) {
                    free(clip.p);
                    clip = got;
                    clipline = 0;
                } else free(got.p);
                osc = 2;
                return;
            }
            from = i;
        }
        long long ms = until - now_ms();
        size_t at0 = s ? (size_t)(s - in.p) : 0;
        if (ms <= 0 || !fill((int)ms)) { if (osc == 1) osc = 0; return; }
        if (s) s = in.p + at0;      // fill may have moved the buffer
    }
}

// ---- search ----------------------------------------------------------------

static str query;

static int upper(u8 c, u8 before) { return (c >= 'A' && c <= 'Z') || (before == 0xc3 && c >= 0x80 && c <= 0x9e && c != 0x97); }

static int matches(const char *p, const char *q, u32 n) {       // q is lower case
    for (u32 i = 0; i < n; i++) {
        if (p[i] == q[i]) continue;
        if (!upper((u8)p[i], i ? (u8)p[i - 1] : 0) || ((u8)p[i] | 0x20) != (u8)q[i]) return 0;
    }
    return 1;
}

static int folds(const char *q, u32 n) {     // case matters only if there is a capital in it
    for (u32 i = 0; i < n; i++) if (upper((u8)q[i], i ? (u8)q[i - 1] : 0)) return 0;
    return 1;
}

static const char *seek(const char *p, size_t n, const char *q, u32 m, int fold) {      // first match in p..p+n
    if (!m || m > n) return NULL;
    const char *e = p + (n - m);
    char a = q[0] | 0x20, z = q[m - 1] | 0x20;
#ifdef __SSE2__                     // first and last byte of 16 places at a time
    const __m128i bit = _mm_set1_epi8(0x20), va = _mm_set1_epi8(a), vz = _mm_set1_epi8(z);
    for (; e - p >= 16; p += 16) {
        __m128i x = _mm_cmpeq_epi8(_mm_or_si128(_mm_loadu_si128((const __m128i *)p), bit), va),
                y = _mm_cmpeq_epi8(_mm_or_si128(_mm_loadu_si128((const __m128i *)(p + m - 1)), bit), vz);
        for (u32 k = (u32)_mm_movemask_epi8(_mm_and_si128(x, y)); k; k &= k - 1) {
            const char *c = p + __builtin_ctz(k);
            if (fold ? matches(c, q, m) : !memcmp(c, q, m)) return c;
        }
    }
#endif
    for (; p <= e; p++)
        if ((*p | 0x20) == a && (p[m - 1] | 0x20) == z && (fold ? matches(p, q, m) : !memcmp(p, q, m))) return p;
    return NULL;
}

// Case matters only if the query contains a capital. dir < 0: last hit in front
// of from. Wraps around. UINT32_MAX: none.
static u32 find(u32 from, int dir) {
    u32 n = (u32)query.n, tot = len();
    const char *q = query.p;
    if (!n || n > tot) return UINT32_MAX;
    int fold = folds(q, n);
    gap_to(tot);
    if (dir < 0) {
        for (u32 k = 0, p = from; k <= tot; k++) {
            p = p ? p - 1 : tot;
            if (p <= tot - n && (fold ? matches(buf + p, q, n) : !memcmp(buf + p, q, n))) return p;
        }
        return UINT32_MAX;
    }
    for (int pass = 0; pass < 2; pass++) {
        u32 a = pass ? 0 : from, e = pass && from + n < tot ? from + n : tot;
        if (e < a + n) continue;
        const char *h = seek(buf + a, e - a, q, n, fold);
        if (h) return (u32)(h - buf);
    }
    return UINT32_MAX;
}

static int hit(u32 p) {
    if (p == UINT32_MAX) { say("Not found"); return 0; }
    anchor = p;
    cur = p + (u32)query.n;
    sel = 1;
    want = -1;
    return 1;
}

static void search(void) {
    u32 cur0 = cur, a0 = anchor, a, b;
    int s0 = sel, fresh = 1, there = 0;     // there: the selection is a hit
    if (selrange(&a, &b)) {
        if (b - a == query.n && find(a, 1) == a) there = hit(find(b, 1));   // ^F on a hit: the next one
        else if (b - a < 200 && !memchr(span(a, b), '\n', b - a)) {
            query.n = 0;
            sadd(&query, span(a, b), b - a);
            there = hit(a);
        }
    }
    pr = &query;
    prlabel = "Find: ";
    say("^F Next  ↑ Previous  Enter Done  Esc Cancel");
    for (;;) {
        int k = key();
        msg = "";
        if (k == '\r' || k == '\n') {
            if (fresh && !there) hit(find(a, 1));
            break;
        }
        if (k == K_ESC || k == C('q') || k == C('c')) { cur = cur0; anchor = a0; sel = s0; break; }
        if (k == K_DOWN || k == C('f')) hit(find(fresh && !there ? a : cur, 1));
        else if (k == K_UP) hit(find(sel ? anchor : cur, -1));
        else {
            if (fresh && (k == K_TEXT || k == K_PASTE || k == 0x7f)) { query.n = 0; if (k == 0x7f) { fresh = 0; continue; } }
            if (!prkey(k)) continue;
            if (!query.n || !hit(find(a, 1))) { cur = a; sel = 0; }
        }
        fresh = 0;
        follow = 1;
    }
    pr = NULL;
}

// ---- commands --------------------------------------------------------------

static void put(const char *s, u32 n, int kind) {
    u32 a, b;
    if ((uint64_t)len() + n > MAXLEN) { say("File too big (max. 4 GB)"); return; }
    if (selrange(&a, &b)) lastkind = 0;
    else if (kind == TYPE && cur && issp(at(cur - 1)) && !issp(s[0])) lastkind = 0;   // undo word by word
    replace(a, b, s, n, kind);
}

static void rub(u32 a, u32 b, int kind) {
    u32 x, y;
    if (selrange(&x, &y)) { a = x; b = y; kind = OTHER; }
    if (a != b) replace(a, b, "", 0, kind);
}

static void go(u32 p, int k) {
    if (!(k & SHIFT)) sel = 0;
    else if (!sel) { anchor = cur; sel = 1; }
    cur = p;
    want = -1;
}

static void vert(long d, int k) {
    u32 l = lineof(cur);
    struct vrow r = row_at(l, UINT32_MAX, cur);
    long w = want >= 0 ? want : (long)(colat(l, cur) - r.c0);
    if (move_rows(&l, &r.k, d)) go(offat(l, r.k, (u32)w), k);
    else go(d < 0 ? 0 : len(), k);
    want = w;
}

static void newline(void) {
    str s = { 0 };
    u32 a, b;
    selrange(&a, &b);
    u32 p = lstart(lineof(a));
    sputs(&s, "\n");
    for (; p < a && (at(p) == ' ' || at(p) == '\t'); p++) { char c = at(p); sadd(&s, &c, 1); }
    put(s.p, (u32)s.n, TYPE);
    free(s.p);
}

static void indent(int out) {
    u32 a, b, k = 0;
    int had = selrange(&a, &b);
    u32 l0 = lineof(a), l1 = lineof(b);
    if (l1 > l0 && lstart(l1) == b) l1--;
    step(OTHER);
    for (u32 l = l0; l <= l1; l++) {
        u32 p = lstart(l), e = lend(l);
        if (out) {
            k = p < e && at(p) == '\t';
            if (!k) while (k < (u32)iw && p + k < e && at(p + k) == ' ') k++;
            if (k) change(p, k, "", 0);
        } else if (e > p) change(p, 0, tabs ? "\t" : "        ", tabs ? 1 : (u32)iw);
    }
    want = -1;
    if (had) {
        anchor = lstart(l0);
        cur = l1 + 1 < nlines() ? lstart(l1 + 1) : len();
    } else {
        sel = 0;                    // may be on but empty, the anchor would go stale
        if (out) cur = cur > lstart(l0) + k ? cur - k : lstart(l0);
    }
}

static void tab(void) {
    u32 a, b;
    if (selrange(&a, &b) && lineof(a) != lineof(b)) { indent(0); return; }
    u32 w = (u32)iw - colat(lineof(a), a) % (u32)iw;
    put(tabs ? "\t" : "        ", tabs ? 1 : w, TYPE);
}

static void backspace(void) {
    u32 a = lstart(lineof(cur)), k = 0;
    while (k < cur - a && at(a + k) == ' ') k++;
    if (!tabs && k && k == cur - a && k % (u32)iw == 0) rub(cur - (u32)iw, cur, BACK);
    else rub(prevc(cur), cur, BACK);
}

static void copy(int cut) {
    u32 a, b;
    clipline = !selrange(&a, &b);
    if (clipline) {
        u32 l = lineof(cur);
        a = lstart(l);
        b = l + 1 < nlines() ? lstart(l + 1) : len();
        if (a == b) return;
    }
    set_clip(a, b);
    if (cut) replace(a, b, "", 0, OTHER);
}

static void paste(void) {
    u32 a, b;
    get_clip();
    if (!clip.n) return;
    if (!selrange(&a, &b) && clipline) {
        u32 c = cur;
        if ((uint64_t)len() + clip.n > MAXLEN) return;
        a = lstart(lineof(cur));
        step(OTHER);
        change(a, 0, clip.p, (u32)clip.n);
        cur = c + (u32)clip.n;
        sel = 0;
        want = -1;
    } else put(clip.p, (u32)clip.n, OTHER);
}

static void goto_line(u32 l) {
    if (l < 1) l = 1;
    if (l > nlines()) l = nlines();
    go(lstart(l - 1), 0);
}

static void ask_line(void) {        // the text follows while the number is typed
    static str s;
    u32 cur0 = cur, a0 = anchor;
    int s0 = sel;
    s.n = 0;
    pr = &s;
    prlabel = "Go to line: ";
    say("1 to %u  Enter Done  Esc Cancel", nlines());
    for (;;) {
        int k = key();
        u32 n = 0;
        if (k == '\r' || k == '\n') break;
        int end = k == K_ESC || k == C('q') || k == C('c');
        if (end) s.n = 0;
        else if (!prkey(k)) continue;
        for (u32 i = 0; i < s.n && n < 9; i++) if (s.p[i] >= '0' && s.p[i] <= '9') s.p[n++] = s.p[i];
        s.n = n;
        if (n) { sadd(&s, "", 1); s.n = n; goto_line((u32)strtoul(s.p, NULL, 10)); }
        else { cur = cur0; anchor = a0; sel = s0; follow = 1; }
        if (end) break;
    }
    pr = NULL;
    msg = "";
}

// ---- links -----------------------------------------------------------------

static void heading(const char *id) {   // the one that GitHub gives this id
    for (u32 l = 0; l < nlines(); l++) {
        u32 p = lstart(l), e = lend(l);
        const char *h = id;
        states(l);
        while (p < e && at(p) == ' ') p++;
        if (*lst(l) || p == e || at(p) != '#') continue;
        while (p < e && (at(p) == '#' || at(p) == ' ')) p++;
        while (e > p && (at(e - 1) == '#' || at(e - 1) == ' ')) e--;
        for (u8 c, was = 0; p < e; p++, was = c) {
            c = (u8)at(p);
            if (c == 0xe2 || c >= 0xf0) { p += c == 0xe2 ? 2 : 3; continue; }     // dashes, quotes, symbols, emoji
            if (upper(c, was)) c |= 0x20;
            else if (c == ' ') c = '-';
            else if (!isw((char)c) && c != '-') continue;
            if (c != (u8)*h) break;
            h++;
        }
        if (p >= e && !*h) { go(lstart(l), 0); top = l; topk = 0; return; }
    }
    say("No heading #%s", id);
}

static void unescape(char *s) {     // %20
    char *w = s;
    for (; *s; s++) {
        char h[3] = { s[1], s[1] ? s[2] : 0, 0 }, *e;
        unsigned long v = strtoul(h, &e, 16);
        if (*s == '%' && e == h + 2 && v) { *w++ = (char)v; s += 2; } else *w++ = *s;
    }
    *w = 0;
}

static void desktop(char *what) {   // opens it with whatever the desktop has for it
    posix_spawn_file_actions_t fa;
    posix_spawnattr_t sa;
    pid_t pid;
    while (waitpid(-1, NULL, WNOHANG) > 0) ;    // the ones before
    posix_spawn_file_actions_init(&fa);
    for (int fd = 0; fd < 3; fd++) posix_spawn_file_actions_addopen(&fa, fd, "/dev/null", O_RDWR, 0);
    posix_spawnattr_init(&sa);
    posix_spawnattr_setflags(&sa, POSIX_SPAWN_SETSID);          // it may outlive the terminal
    int e = posix_spawnp(&pid, "xdg-open", &fa, &sa, (char *[]){ "xdg-open", what, NULL }, environ);
    if (e) say("xdg-open: %s", strerror(e)); else say("Opening %s", what);
    posix_spawn_file_actions_destroy(&fa);
    posix_spawnattr_destroy(&sa);
}

static void nested(char *path, char *where) {   // a second cano on top, ^Q there leads back
    char *args[] = { "cano", where, "--", path, NULL };
    pid_t pid;
    restore();
    if (!name && !len() && !modified()) execv("/proc/self/exe", args);      // nothing to come back to
    int e = posix_spawn(&pid, "/proc/self/exe", NULL, NULL, args, environ);
    if (!e) while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) ;
    enter();
    title();
    resized = 1;
    if (e) say("%s: %s", path, strerror(e));
}

static void open_file(char *path, char *where) {    // where: +LINE or +#HEADING
    static char head[8192];
    struct stat st = { 0 };
    int fd = open(path, O_RDONLY | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) { say("%s: %s", path, strerror(errno)); return; }
    fstat(fd, &st);
    ssize_t n = read(fd, head, sizeof head);
    close(fd);
    if (name && !isnew && st.st_dev == disk.st_dev && st.st_ino == disk.st_ino) {
        if (where[1] == '#' && where[2]) heading(where + 2); else goto_line((u32)strtoul(where + 1, NULL, 10));
    } else if (S_ISREG(st.st_mode) && n >= 0 && !memchr(head, 0, (size_t)n)) nested(path, where);
    else desktop(path);
}

static void open_link(char *u) {
    static str path, where;
    size_t k = strspn(u, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+.-");
    if (k && u[k] == ':') {
        if (!strncasecmp(u, "http:", 5) || !strncasecmp(u, "https:", 6) || !strncasecmp(u, "mailto:", 7)) desktop(u);
        else say("Not opened: %s", u);
        return;
    }
    char *id = strchr(u, '#');
    if (id) *id++ = 0; else id = "";
    if (*id) unescape(id);
    unescape(u);
    if (!*u) { if (*id) heading(id); else goto_line(1); return; }
    const char *b = name ? strrchr(name, '/') : NULL;
    path.n = where.n = 0;
    if (*u != '/') { if (b) sadd(&path, name, (size_t)(b - name) + 1); else sputs(&path, "./"); }
    sputs(&path, u);
    sadd(&path, "", 1);
    fmt(&where, "+#%s", id);
    sadd(&where, "", 1);
    open_file(path.p, where.p);
}

// ---- go to everything ------------------------------------------------------
//
// ^P reads the files below the current folder while no key comes: names first,
// then definitions and text. Every change of the query starts over. All of it is
// dropped again afterwards, so nothing has to be kept up to date.

#define MAXSRC 100000               // files
#define MAXSRCLEN (4u << 20)        // only the name of longer ones
#define MAXSRCS ((size_t)256 << 20) // all texts together
#define HITS 500

struct src { u32 path, n, s0, s1; size_t at; u8 got; };     // text at..at+n, definitions s0..s1, got: 2 for this file
struct sym { u32 at, n, mask; };    // in the text of its file; mask: letters in it
struct hit { u32 score, src, at, n; u8 kind; };             // the name, or the line for INTEXT
enum { INNAME, INSYM, INUSE, INTEXT };

static str paths, texts, goq;       // goq: what was typed
static struct src *srcs;
static struct sym *syms;
static u32 nsrc, csrc, nsym, csym, nextsrc;
static struct hit hits[HITS];
static u32 nhits, pick, hittop, hitat, hitrows;     // hitat: row of the first one
static struct { const char *q; u32 n, mask; } term[8];      // all of them must be found
static u32 nterm;
static int gofold, stale;           // stale: goq has changed
static int exact;                   // only definitions of def, at least this good, see defines(), or where it is used
#define USES 9

static void add_src(size_t path) {
    if (nsrc == csrc) srcs = grow(srcs, (csrc = csrc * 2 + 256) * sizeof *srcs);
    srcs[nsrc++] = (struct src){ .path = (u32)path };
}

static int gitfd = -1;              // what git ls-files says comes from here
static pid_t gitpid;
static str dirs;                    // without git: the folders that walk() found
static size_t dirat;

static void list_start(void) {      // git knows .gitignore
    posix_spawn_file_actions_t fa;
    int fd[2];
    paths.n = dirs.n = dirat = nsrc = 0;
    sadd(&dirs, "", 1);
    if (pipe2(fd, O_CLOEXEC)) return;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_addopen(&fa, 0, "/dev/null", O_RDONLY, 0);
    posix_spawn_file_actions_adddup2(&fa, fd[1], 1);
    posix_spawn_file_actions_addopen(&fa, 2, "/dev/null", O_WRONLY, 0);
    // fsmonitor would be a program that the repository chooses
    char *args[] = { "git", "-c", "core.fsmonitor=false", "ls-files", "-coz", "--exclude-standard", NULL };
    if (posix_spawnp(&gitpid, "git", &fa, NULL, args, environ)) close(fd[0]); else gitfd = fd[0];
    posix_spawn_file_actions_destroy(&fa);
    close(fd[1]);
}

static int git_end(void) {
    int st = 1;
    close(gitfd);
    gitfd = -1;
    while (waitpid(gitpid, &st, 0) < 0 && errno == EINTR) ;
    return st;
}

static int walk(long long end) {    // near files first, 1: there is more
    static str d;
    for (; dirat < dirs.n && nsrc < MAXSRC; dirat += strlen(dirs.p + dirat) + 1) {
        if (now_ms() >= end) return 1;
        d.n = 0;
        sputs(&d, dirs.p + dirat);
        size_t dn = d.n;
        sadd(&d, "", 1);
        DIR *h = opendir(dn ? d.p : ".");
        for (struct dirent *e; h && (e = readdir(h)) && nsrc < MAXSRC; ) {
            struct stat st;
            int t = e->d_type;
            if (e->d_name[0] == '.') continue;
            d.n = dn;
            sputs(&d, e->d_name);
            sadd(&d, "", 1);
            if (t == DT_UNKNOWN && !lstat(d.p, &st)) t = IFTODT(st.st_mode);
            if (t == DT_REG) { add_src(paths.n); sadd(&paths, d.p, d.n); }
            else if (t == DT_DIR && strcmp(e->d_name, "node_modules") && strcmp(e->d_name, "target") && strcmp(e->d_name, "__pycache__")) {
                sadd(&dirs, d.p, d.n - 1);
                sadd(&dirs, "/", 2);
            }
        }
        if (h) closedir(h);
    }
    return 0;
}

// Goes on with the list of the files, 1: there is more. wait: finish it, else a key ends it.
static int list_files(int wait) {
    static char b[65536];
    if (gitfd < 0) return walk(wait ? LLONG_MAX : now_ms() + 12);
    struct pollfd on[] = { { gitfd, POLLIN, 0 }, { 0, POLLIN, 0 } };
    if (poll(on, wait ? 1 : 2, wait ? -1 : 100) <= 0 || !on[0].revents) return 1;
    ssize_t n = read(gitfd, b, sizeof b);
    if (n > 0) sadd(&paths, b, (size_t)n);
    if (n > 0 || (n < 0 && errno == EINTR)) return 1;
    if (git_end()) { paths.n = 0; return 1; }       // no repository or no git
    for (size_t i = 0, l; i < paths.n && nsrc < MAXSRC; i += l + 1) {
        l = strlen(paths.p + i);
        if (l && paths.p[i + l - 1] != '/') add_src(i);
    }
    return 0;
}

static u32 letters(const char *s, u32 n) {
    u32 m = 0;
    for (u32 i = 0; i < n; i++) m |= 1u << ((s[i] | 0x20) & 31);
    return m;
}

static u32 symrun;                  // counts the files that were looked at

static void add_sym(const char *text, const char *s, u32 n) {
    static struct { u32 h, run; } seen[8192];
    if (*s >= '0' && *s <= '9') return;
    u32 h = hash(s, n), i = h;
    for (; seen[i % 8192].run == symrun; i++) {     // only the first one in a file
        if (seen[i % 8192].h == h) return;
        if (i - h > 32) break;
    }
    seen[i % 8192].h = h;
    seen[i % 8192].run = symrun;
    if (nsym == csym) syms = grow(syms, (csym = csym * 2 + 1024) * sizeof *syms);
    syms[nsym++] = (struct sym){ (u32)(s - text), n, letters(s, n) };
}

// What a line of code defines, judged by its looks: a word behind fn, class, let...,
// type name( without a semicolon at the end, name = and type name;
static void line_syms(const char *text, const char *p, const char *e, u32 fl) {
    enum { SURE = 1, TAGGED, OTHERS, SKIP };    // TAGGED: struct x, but not struct x y
    static struct wtab kinds;
    if (!kinds.e[hash("fn", 2) % NWORDS].n) {
        add_words(&kinds, " fn func function fun def class trait interface type mod module namespace let var val local macro_rules object record protocol table view procedure trigger define ", SURE);
        add_words(&kinds, " struct union enum ", TAGGED);
        add_words(&kinds, " return if else elif for while switch case goto do break continue throw throws new delete await yield import from use using package include require raise assert del print echo exit in is and or select insert update drop alter where with try catch finally except then when match go defer sizeof ", OTHERS);
        add_words(&kinds, " mut not exists replace temp temporary unique static async unsafe ", SKIP);
    }
    const char *last = NULL, *typed = NULL, *q;
    u32 ln = 0, tn = 0, nw = 0;         // words so far
    int def = 0, list = 0, semi = fl & PRE || (fl & ~(u32)CALLS) == 0;
    while (p < e) {
        char c = *p;
        if (isw(c)) {
            const char *w = p;
            while (p < e && isw(*p)) p++;
            u32 n = (u32)(p - w);
            int k = word(&kinds, w, n, fl & NOCASE);
            if (n == 5 && !memcmp(w, "const", 5)) k = fl & (MLBT | RUSTQ) ? SURE : SKIP;
            if (k == OTHERS && !nw) return;
            for (q = p; q < e && *q == ' '; ) q++;
            if (def && !k && (def == SURE || q == e || !(isw(*q) || *q == '*' || *q == '&'))) { add_sym(text, w, n); return; }
            if (def == TAGGED) def = 0;
            if (k == SURE || k == TAGGED) def = k;
            last = w;
            ln = n;
            nw++;
        } else if (c == ' ' || c == '\t' || c == '*' || c == '&' || c == '?' || c == '!') p++;
        else if (c == '(') {
            int d = 0;
            for (q = p; q < e; q++) if (*q == '(') d++; else if (*q == ')' && !--d) break;
            if (def) { if (q == e) return; p = q + 1; continue; }       // func (r *T) name(
            if (fl & NOCASE) return;                                    // SQL: DEFAULT (...
            if (last && e[-1] != ';' && (nw > 1 || (q < e && (e[-1] == '{' || (fl & VAR && q == p + 1))))) add_sym(text, last, ln);
            return;
        } else if (c == ':') {
            if (p + 1 < e && p[1] == ':') { p += 2; continue; }
            if (!typed) { typed = last; tn = ln; }
            p++;
        } else if (c == '=') {
            if (p + 1 < e && (p[1] == '=' || p[1] == '>')) return;
            if (fl & (TRIPLE | MLBT) && p[-1] != ' ' && p[-1] != ':') return;       // f(x=1), <a b=...>
            if (typed) add_sym(text, typed, tn); else if (last) add_sym(text, last, ln);
            return;
        } else if (c == ',' || c == ';' || c == '[') {
            if (!semi || !last || (!list && nw < 2)) return;
            add_sym(text, last, ln);
            if (c != ',') return;
            list = 1;
            p++;
        } else if (c == '<') {
            int d = 0;
            for (; p < e; p++) if (*p == '<') d++; else if (*p == '>' && !--d) break;
            p++;
        } else return;
    }
}

static void add_syms(const char *text, u32 n, const struct lang *g) {
    if (!g || g->fl & LAX || !(g->fl & (CALLS | VAR | MD))) return;
    int fence = 0;
    symrun++;
    for (const char *p = text, *end = text + n, *nl; p < end; p = nl + 1) {
        const char *e = nl = memchr(p, '\n', (size_t)(end - p));
        if (!nl) e = nl = end;
        while (p < e && (*p == ' ' || *p == '\t')) p++;
        while (e > p && (e[-1] == ' ' || e[-1] == '\r')) e--;
        if (p == e) continue;
        if (g->fl & MD) {
            if (e - p > 2 && (!memcmp(p, "```", 3) || !memcmp(p, "~~~", 3))) fence = !fence;
            if (fence || *p != '#') continue;
            while (p < e && (*p == '#' || *p == ' ')) p++;
            if (p < e) add_sym(text, p, e - p > 200 ? 200 : (u32)(e - p));
        } else if (*p == '#' && g->fl & PRE) line_syms(text, p + 1, e, g->fl);
        else if (isw(*p)) line_syms(text, p, e, g->fl);
    }
}

static const char *bol(const char *t, const char *p) { const char *q = memrchr(t, '\n', (size_t)(p - t)); return q ? q + 1 : t; }

// ---- go to definition ------------------------------------------------------
//
// Only lines with the name in them are looked at, mostly by line_syms(). The indentation tells what
// the blocks are: the name is looked for in those around the place, then in the file, then in the project.

#define NONE UINT32_MAX
#define DEFLINE 4000                // so much of a line is looked at

static struct { const char *q, *type; u32 n, tn; int member; } def;     // the name; of x.name also the type of x

static u32 next_name(const char *t, u32 i, u32 e, const char *q, u32 m) {    // the next q in i..e that is a whole word
    for (const char *p = t + i; (p = seek(p, (size_t)(t + e - p), q, m, 0)); p++)
        if ((p == t || !isw(p[-1])) && (p + m == t + e || !isw(p[m]))) return (u32)(p - t);
    return NONE;
}

static const char *skip(const char *p, const char *e, const char *set) { while (p < e && *p && strchr(set, *p)) p++; return p; }

static const char *eol(const char *p, const char *e) { const char *q = memchr(p, '\n', (size_t)(e - p)); return q ? q : e; }

static u32 op_at(u32 p) { return p && at(p - 1) == '.' ? 1 : p > 1 && ((at(p - 2) == '-' && at(p - 1) == '>') || (at(p - 2) == ':' && at(p - 1) == ':')) ? 2 : 0; }    // length of a . -> or :: in front of p

enum { PLAIN, FIELDS, VALUES };
static const char *head, *heade;    // behind the word that told owner(), and where the line or the { is

static const char *const kinds[] = { "enum", "struct", "union", "class", "interface", "impl", "trait", "object", "record", "protocol", "extension" };

// What the block is that p is in: of a struct or class, of an enum or code. open: its { if that is
// in the same line, else the line above that is not as far in opens it. h: gets that line.
static int owner(const char *t, const char *p, const char *open, const struct lang *g, const char **h) {
    const char *a = *h = bol(t, p), *e = open, *b;
    size_t in = (size_t)(skip(a, p, " \t") - a);
    int far = 1000;
    if (!open) do {
        if (!in || *h == t || !far--) return PLAIN;
        e = *h - 1;
        *h = bol(t, e);
        b = skip(*h, e, " \t");
    } while (b == e || (size_t)(b - *h) >= in || strchr("#{", *b) || (g->bo && e[-1] == ':'));
    a = *h;
    for (b = a; open && b < open; b++) if (strchr("{};", *b)) a = b + 1;
    heade = e;
    for (size_t i = 0; i < sizeof kinds / sizeof *kinds; i++) {
        u32 o = next_name(t, (u32)(a - t), (u32)(e - t), kinds[i], (u32)strlen(kinds[i]));
        if (o == NONE || memchr(a, '(', (size_t)(t + o - a))) continue;
        head = t + o + strlen(kinds[i]);
        for (b = skip(head, e, " "); b < e && isw(*b); ) b++;
        b = skip(b, e, " \r");
        if (g->fl & PRE && b < e && *b != '{' && *b != ':') continue;      // struct x *f() {
        return i ? FIELDS : VALUES;
    }
    return PLAIN;
}

static u32 block_name(const char *t, u32 n, const char *h, const struct lang *g, const char **s) {     // of the block that owner() found in line h
    const char *b = head, *x, *end = n - (heade - t) > 100000 ? heade + 100000 : t + n;
    int d = 0;
    if (g->fl & USETAB) b = has(h, (u32)(heade - h), 0, "type ") ? h + 5 : h;        // type x struct {
    else {
        if (b < heade && *b == '<') while (b < heade && (d += *b == '<' ? 1 : *b == '>' ? -1 : 0)) b++;
        if (d == 0 && b < heade && *b == '>') b++;
        if (b < heade && (x = memmem(b, (size_t)(heade - b), " for ", 5))) b = x + 5;             // impl y for x
        b = skip(b, heade, " ");
        if (has(b, (u32)(heade - b), 0, "class ")) b += 6;
    }
    for (x = b; x < heade && isw(*x); ) x++;
    if (x == b && g->fl & PRE) {            // struct { ... } x;
        for (d = 0, x = heade; x < end && (*x != '}' || --d); x++) d += *x == '{';
        b = skip(x + (x < end), end, " *&");
        for (x = b; x < end && isw(*x); ) x++;
    }
    *s = b;
    return (u32)(x - b);
}

// Does its line define the name at p? 1: it only gives it a value, 2: yes, 3: for the whole file or
// as a member, 4: of the right type. inner: in a block that begins and ends in this line.
static int defines(const char *t, u32 n, u32 p, const struct lang *g, int *inner) {
    const char *s = t + p, *z = s + def.n, *a0 = bol(p > DEFLINE ? s - DEFLINE : t, s);
    if (s - a0 == DEFLINE) return 0;
    const char *a = skip(a0, s, " \t"), *e = eol(s, z - t + DEFLINE < n ? z + DEFLINE : t + n), *open[8] = { 0 }, *shut = NULL, *x, *h;
    char prev = 0;                      // in front of the name
    int d = 0, eq = 0, col = a > a0, loop = 0, k = 0, in = 0, own;
    while (e > z && (e[-1] == ' ' || e[-1] == '\r')) e--;
    if (*a == '#' && g->fl & PRE) { a++; col = 0; }
    else if (!isw(*a) && !strchr("{}", *a)) return 0;
    for (x = a; x < s; x++) {           // to the statement with the name
        int w = d || (x > a0 && isw(x[-1])) ? 0 : s - x > 3 && !memcmp(x, "for", 3) ? 3 : g->fl & USETAB && s - x > 2 && !memcmp(x, "if", 2) ? 2 : 0;
        if (w && !isw(x[w])) { a = skip(x + w, s, " ("); x = a - 1; loop = 1; prev = 0; continue; }     // Go: if x := f(); x {
        if (*x == '(' || *x == '[' || (*x == '{' && (d || eq))) d++;
        else if (d && strchr(")]}", *x)) d--;
        else if (!d && strchr(";{}", *x)) {
            if (*x == '{' && in < 7) open[++in] = x; else if (*x == '}') shut = in ? open[in--] : NULL;
            a = x + 1;
            eq = 0;
        } else if (!d && *x == '=') eq = 1;
        if (!strchr(" \t*&", *x)) prev = *x;
    }
    *inner = in ? 1 : loop ? 2 : 0;
    const char *next = skip(z, e, " ");
    u32 rest = (u32)(e - next);
    char c = rest ? *next : 0, c1 = rest > 1 ? next[1] : 0;
    int sets = c == '=' && c1 != '=' && c1 != '>', expr = !eq && memmem(a, (size_t)(s - a), "&& ", 3);
    if (sets && s - a0 >= 5 && (!memcmp(s - 5, "self.", 5) || !memcmp(s - 5, "this.", 5))) return 1;
    if (d) return 0;
    a = skip(a, s, " \t");
    for (x = z; x < e; x++) {           // and its end
        if (*x == '(' || *x == '[' || (*x == '{' && (d || eq))) d++;
        else if (d && strchr(")]}", *x)) d--;
        else if (!d && *x == '}') { e = x; break; }
        else if (!d && strchr(";{", *x)) { e = x + 1; break; }
        else if (!d && *x == '=') eq = 1;
    }
    own = owner(t, s, open[in], g, &h);
    if (own == VALUES && (!prev || strchr("{,", prev)) && (!c || strchr(",=}({", c))) k = 2;
    else if (own == FIELDS && g->bo && ((c == ':' && c1 != ':') || (g->fl & USETAB && s == a))) k = 2;
    else if (g->bo && prev == '}' && c && strchr(";,=[", c)) k = !shut || owner(t, s, shut, g, &h) ? 2 : 0;       // struct { ... } name;
    else if (loop && (!isw(c) || has(next, rest, 0, "in ") || has(next, rest, 0, "of ")) && (memmem(z, (size_t)(e - z), " in ", 4) || memmem(z, (size_t)(e - z), " of ", 4) || (!eq && memmem(z, (size_t)(e - z), " : ", 3)))) k = 2;
    else if (g->fl & USETAB && (!prev || prev == ',') && (c == ',' || c == ':') && memmem(z, (size_t)(e - z), ":=", 2)) k = 2;
    else if (!g->bo && ((s - a > 3 && !memcmp(s - 4, " as ", 4)) || (eq && (!prev || prev == ',') && (sets || c == ',')))) k = 1;     // a, b = ...
    else if (isw(*a) && !expr && (s > a || (c && strchr("=(:;,[{", c)))) {
        u32 was = nsym;
        symrun++;
        line_syms(t, a, e, g->fl);
        for (u32 i = was; i < nsym; i++) if (syms[i].at == p) k = 2;
        if (k && s == a && sets && e[-1] != ',') k = 1;
        // int a = 1, b;
        if (!k && nsym > was && g->bo && prev == ',' && t + syms[was].at > a && t + syms[was].at < s && (!c || strchr(",;=[", c))) k = 2;
        nsym = was;
    }
    if (k < 2) return k && !g->bo && s == a0 ? 3 : k;
    if (def.member) {
        if (!def.tn || (own = owner(t, s, open[in], g, &h)) == PLAIN) return own == FIELDS ? 3 : 2;
        u32 m = block_name(t, n, h, g, &x);
        return m == def.tn && !memcmp(x, def.type, m) ? 4 : own == FIELDS ? 3 : 2;
    }
    if (own == VALUES) { *inner = 0; return *h == ' ' || *h == '\t' ? 2 : 3; }
    return *inner || col ? 2 : 3;
}

static u32 param(const char *t, u32 n, u32 i, const struct lang *g) {   // the name in the ( ) that open at i
    for (u32 d = 0, end = n - i > 4000 ? i + 4000 : n; i < end; i++) {
        char c = t[i];
        if (c == '(') d++;
        else if (c == ')') d--;
        else if (!d && !isw(c) && c != ' ') break;      // Go has several
        if (!d || !isw(c)) continue;
        u32 w = i, b = i - 1;
        while (i < end && isw(t[i])) i++;
        u32 z = i--;
        if (z - w != def.n || memcmp(t + w, def.q, def.n)) continue;
        while (issp(t[b])) b--;
        while (z < n && issp(t[z])) z++;
        if (g->fl & USETAB ? t[b] == '(' || t[b] == ',' : z < n && strchr(",):=[?", t[z]) && !strchr(":=.", t[b])) return w;
    }
    return NONE;
}

static u32 arrow_param(const char *t, u32 n, u32 i, u32 e, const struct lang *g) {     // (name) => or name => in i..e
    for (const char *x = t + i, *y; (x = memmem(x, (size_t)(t + e - x), "=>", 2)); x += 2) {
        for (y = x; y > t + i && y[-1] == ' '; ) y--;
        if (y - (t + i) >= def.n && next_name(t, (u32)(y - t) - def.n, (u32)(y - t), def.q, def.n) != NONE) return (u32)(y - t) - def.n;
        if (y == t + i || y[-1] != ')') continue;
        int d = 0;
        do if (*--y == ')') d++; else if (*y == '(') d--; while (d && y > t + i);
        u32 o = param(t, n, (u32)(y - t), g);
        if (!d && o != NONE) return o;
    }
    return NONE;
}

// The definition that can be seen from p in this file, which must be in one piece.
static u32 scope_def(u32 p) {
    u32 in = NONE, weak = NONE, maybe = NONE, n = len(), first = lineof(p);
    int block = lang->bo != NULL, inner;    // else giving it a value makes a variable, and it is seen in the whole function
    for (u32 l = first + 1; l--; ) {
        u32 a = lstart(l), e = lend(l), i = a, col = 0, o, was = nsym;
        if (e - a > DEFLINE) e = a + DEFLINE;
        while (i < e && (buf[i] == ' ' || buf[i] == '\t')) i = a + adv(buf + a, e - a, i - a, &col);
        if (i == e || (block && col > in)) continue;
        states(l);
        if (*lst(l)) continue;              // in a comment or a string
        int pre = buf[i] == '#' && lang->fl & PRE;
        if (block && !(lang->fl & PRE) && col < in && (o = arrow_param(buf, n, i, e, lang)) != NONE) return o;
        if (!pre && !isw(buf[i]) && !strchr("{}", buf[i])) continue;
        if (block && (buf[e - 1] == ':' || (e - i > 2 && !memcmp(buf + e - 2, ":;", 2)))) continue;       // labels
        for (o = i; (o = next_name(buf, o, e, def.q, def.n)) != NONE; o += def.n) {
            int k = defines(buf, n, o, lang, &inner);
            if (!k || (l == first ? o > p && inner : inner == 1 || (inner == 2 && block && col >= in))) continue;
            if (block ? k > 1 : k > 1 && o > i && col <= in && memcmp(buf + i, "for", 3)) return o;
            if (!block) { if (col > in) maybe = o; else weak = o; break; }
        }
        if (pre) continue;
        symrun++;
        if (isw(buf[i])) line_syms(buf, buf + i, buf + e, lang->fl);
        u32 fn = 0, s = nsym > was ? syms[was].at : 0, z = nsym > was ? s + syms[was].n : 0;
        nsym = was;
        if (z) {
            const char *x = memchr(buf + i, '(', e - i);
            while (z < e && buf[z] == ' ') z++;
            if (z < e && buf[z] == '<') z = x ? (u32)(x - buf) : e;
            fn = x && (buf + z == x || has(buf, e, i, "func ") || (!(lang->fl & PRE) && memmem(x, (size_t)(buf + e - x), "=>", 2))) ? (u32)(x - buf) : 0;
            if (fn && s == i && lang->fl & PRE) fn = 0;             // a macro: for_each(x) {
            if (!fn && s > i && !block) fn = z;         // class x:
        }
        if (col < in) {
            if (fn && !has(buf, e, i, "class ") && (o = param(buf, n, fn, lang)) != NONE) return o;
            if (fn && maybe != NONE) weak = maybe;
            if (fn && weak != NONE && in != NONE) return weak;
            in = col;
        }
        if (fn) maybe = NONE;
        else if (col <= in && maybe != NONE) { weak = maybe; maybe = NONE; }
    }
    return weak;
}

// The best one in the file wherever it is, how: see defines(). Of equal ones the closest.
static u32 file_def(u32 p, int *how) {
    u32 best = NONE;
    int inner;
    *how = 0;
    for (u32 o = 0, n = len(); (o = next_name(buf, o, n, def.q, def.n)) != NONE; o += def.n) {
        int k = defines(buf, n, o, lang, &inner);
        if (k < *how || !k || (k == *how && (k == 1 || (o > p ? o - p : p - o) > (best > p ? best - p : p - best)))) continue;
        *how = k;
        best = o;
    }
    return best;
}

static int type_of(u32 p) {         // of what is in front of the . -> or :: at p, 0: unknown
    const char *q = def.q, *a, *b, *e, *x, *y;
    u32 n = def.n, z = p, w, d = NONE;
    int how = 0, op;
    def.member = 1;
    def.tn = 0;
    if (z && buf[z - 1] == '?') z--;                // x?.y
    if (z && buf[z - 1] == ']') for (u32 depth = 0; z; ) { z--; if (buf[z] == ']') depth++; else if (buf[z] == '[' && !--depth) break; }
    for (w = z; w && isw(buf[w - 1]); ) w--;
    if (w == z || (buf[w] >= '0' && buf[w] <= '9')) return 0;
    if ((op = (int)op_at(w)) && buf[p] != ':' && !type_of(w - (u32)op)) return 0;     // x.y.z: y is a member itself
    def.q = buf + w;
    def.n = z - w;
    if (z - w == 4 && !op && (!memcmp(def.q, "self", 4) || !memcmp(def.q, "this", 4))) {     // the class around it
        const char *h = def.q, *was;
        def.n = n;
        do {
            was = h;
            if (owner(buf, h, NULL, lang, &h) == FIELDS) def.tn = block_name(buf, len(), h, lang, &def.type);
            h = skip(h, was, " \t");
        } while (!def.tn && h < bol(buf, was));
        def.q = q;
        return def.tn > 0;
    }
    if (op && buf[p] != ':') { d = file_def(w, &how); if (how == 2) d = NONE; }
    else if (buf[p] != ':') { def.member = 0; d = scope_def(w); def.member = 1; }
    z = d + def.n;
    def.type = def.q;
    def.tn = op && buf[p] != ':' ? 0 : def.n;       // a type itself
    def.q = q;
    def.n = n;
    if (d == NONE) return def.tn > 0;
    a = bol(buf, buf + d);
    e = eol(buf + d, buf + len());
    b = skip(buf + z, e, " ");
    char c = b < e ? *b : 0, c1 = e - b > 1 ? b[1] : 0;
    for (x = buf + d; x > a && x[-1] == ' '; ) x--;
    for (y = x; y > a && isw(y[-1]); ) y--;
    for (size_t i = 0; i < sizeof kinds / sizeof *kinds; i++) if (strlen(kinds[i]) == (size_t)(x - y) && !memcmp(kinds[i], y, (size_t)(x - y))) { def.tn = z - d; return 1; }
    if ((c == ':' && c1 != '=') || (lang->fl & USETAB && c && c != ':' && c != '=')) def.type = skip(b, e, ": &*'?");       // it comes behind the name
    else {
        for (x = buf + d; x > a && strchr(" *&", x[-1]); ) x--;
        while (x > a && x[-1] == ',') {             // int a, b
            for (x--; x > a && !strchr(",({;", x[-1]); ) x--;
            for (y = x = skip(x, e, " "); y < buf + d && *y != ',' && *y != '='; y++) if (isw(*y) && (y == x || !isw(y[-1]))) def.type = y;
            for (x = def.type; x > a && strchr(" *&", x[-1]); ) x--;
        }
        if (x > a && x[-1] == '}') { def.tn = z - d; return 1; }    // struct { ... } x: block_name() calls it like that
        for (def.type = x; def.type > a && isw(def.type[-1]); ) def.type--;
        if ((def.type == x || word(&words, def.type, (u32)(x - def.type), 0) == KEY) && (c == ':' || c == '=')) {       // let x = new T
            def.type = skip(b, e, ":= &");
            if (e - def.type > 4 && !memcmp(def.type, "new ", 4)) def.type += 4;
        }
    }
    for (def.tn = 0; def.type + def.tn < e && isw(def.type[def.tn]); ) def.tn++;
    return def.tn > 0;
}

static void read_src(struct src *f) {
    const char *path = paths.p + f->path;
    struct stat st;
    f->got = 1;
    f->s0 = f->s1 = nsym;
    if (texts.n > MAXSRCS) return;
    int fd = open(path, O_RDONLY | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return;
    if (!fstat(fd, &st) && S_ISREG(st.st_mode) && st.st_size <= MAXSRCLEN) {
        f->at = texts.n;
        if (name && !isnew && st.st_dev == disk.st_dev && st.st_ino == disk.st_ino) {
            f->got = 2;
            if (len() <= MAXSRCLEN) sadd(&texts, span(0, len()), len());        // as it is now, not as saved
        } else {
            size_t want_ = texts.n + (size_t)st.st_size;
            if (want_ > texts.cap) texts.p = grow(texts.p, texts.cap = want_ + want_ / 2 + 65536);
            for (ssize_t r; texts.n < want_ && (r = read(fd, texts.p + texts.n, want_ - texts.n)) > 0; ) texts.n += (size_t)r;
        }
        f->n = (u32)(texts.n - f->at);
        if (f->n && memchr(texts.p + f->at, 0, f->n < 8192 ? f->n : 8192)) { texts.n = f->at; f->n = 0; }
    }
    close(fd);
    if (f->n) add_syms(texts.p + f->at, f->n, lang_for(path));
    f->s1 = nsym;
}

static int edge(const char *s, u32 i) {     // does a part of a name start here?
    return !i || !isw(s[i - 1]) || s[i - 1] == '_' || (s[i] >= 'A' && s[i] <= 'Z' && s[i - 1] >= 'a');
}

// How well q fits s, 0: not at all. In one piece is best, but its letters in the
// right order will do. mark: is set to 1 where they are.
static u32 fuzzy(const char *s, u32 n, const char *q, u32 m, u8 *mark) {
    u32 best = 0, at = 0, i = 0, k = 0;
    for (const char *p = s; (p = seek(p, (size_t)(s + n - p), q, m, gofold)); p++) {
        i = (u32)(p - s);
        u32 v = 600 + (!i ? 200 : edge(s, i) ? 100 : 0) + (m == n ? 200 : 0);
        if (v > best) { best = v; at = i; }
    }
    u32 extra = n - m < 99 ? n - m : 99;        // the shorter name is the better one
    if (best) {
        if (mark) memset(mark + at, 1, m);
        return best - extra;
    }
    if (m < 3 || m > n) return 0;
    #define SAME(a, b) ((a) == (b) || (gofold && (a) >= 'A' && (a) <= 'Z' && ((a) | 32) == (b)))
    for (i = 0; i < n && k < m; i++) if (SAME(s[i], q[k])) k++;
    if (k < m) return 0;
    int v = 300;
    while (k) {                     // back from the end, that gives the shortest piece
        i--;
        if (!SAME(s[i], q[k - 1])) { v -= 10; continue; }
        k--;
        if (mark) mark[i] = 1;
        if (edge(s, i)) v += 25;
    }
    return v < 150 ? 0 : (u32)v - extra;
}

static void add_hit(u32 score, u32 src, u32 at, u32 n, int kind) {
    if (nhits == HITS && score <= hits[HITS - 1].score) return;
    if (kind == INTEXT)             // the line is there already because of what it defines
        for (u32 i = 0; i < nhits; i++) if (hits[i].src == src && hits[i].kind == INSYM && hits[i].at >= at && hits[i].at < at + n) return;
    u32 i = nhits < HITS ? nhits++ : HITS - 1;
    for (; i && hits[i - 1].score < score; i--) hits[i] = hits[i - 1];
    hits[i] = (struct hit){ score, src, at, n, (u8)kind };
}

static void name_hits(void) {
    nterm = 0;
    gofold = !exact && folds(goq.p, (u32)goq.n);
    for (u32 i = 0, j; i < goq.n && nterm < 8; i = j + 1) {
        for (j = i; j < goq.n && goq.p[j] != ' '; ) j++;
        if (j == i) continue;
        term[nterm].q = goq.p + i;
        term[nterm].n = j - i;
        term[nterm++].mask = letters(goq.p + i, j - i);
    }
    nhits = pick = hittop = nextsrc = 0;
    for (u32 f = 0; f < nsrc && !exact; f++) {
        const char *path = paths.p + srcs[f].path, *base = strrchr(path, '/');
        u32 n = (u32)strlen(path), b = base ? (u32)(base - path) + 1 : 0, sum = 0, t = 0, v = 1;
        for (; t < nterm && v; t++) {
            if (!(v = fuzzy(path + b, n - b, term[t].q, term[t].n, NULL)) && (v = fuzzy(path, n, term[t].q, term[t].n, NULL))) v = v > 250 ? v - 250 : 1;
            sum += v;
        }
        if (!nterm) for (u32 i = sum = 1000; i-- > 0; path++) { if (!*path) break; if (*path == '/' && sum > 50) sum -= 50; }
        if (v) add_hit(nterm ? sum / nterm + 60 : sum, f, 0, 0, INNAME);
    }
}

static void def_hits(u32 f) {       // where another file defines it
    struct src *x = &srcs[f];
    if (lang_for(paths.p + x->path) != lang) return;
    if (!x->got) read_src(x);
    const char *t = texts.p + x->at;
    int inner;
    for (u32 o = 0; x->got == 1 && (o = next_name(t, o, x->n, def.q, def.n)) != NONE; o += def.n) {
        int k = defines(t, x->n, o, lang, &inner);
        if (k == 1 && o && t[o - 1] == '.') k = 2;      // self.x =
        if (k > 1 && k >= exact) add_hit((u32)k, f, o, def.n, INSYM);
    }
}

static struct { u32 def; int local, member; } use;  // what the name is that is looked for

static int same_name(u32 o) {       // does the name at o in this file mean that too?
    static struct { const char *q; u32 n; int same; } seen[8];      // types and what was found out about them
    static u32 nseen;
    u32 op = op_at(o), d;
    int how = 0, same = 1;
    if (o == use.def) { nseen = 0; return 1; }
    if (!op) {
        d = scope_def(o);
        if (use.local || d == NONE || d == use.def) return !use.local || d == use.def;
        return !use.member && defines(buf, len(), d, lang, &how) > 2;
    }
    if (use.local || !use.member) return !use.local && (!(lang->fl & PRE) || at(o - 1) == ':');
    const char *type = def.type;
    u32 tn = def.tn, i = 0;
    if (type_of(o - op)) {
        while (i < nseen && (seen[i].n != def.tn || memcmp(seen[i].q, def.type, def.tn))) i++;
        if (i < nseen) same = seen[i].same;
        else {
            d = file_def(o, &how);
            same = how < 4 || d == use.def;
            if (nseen < sizeof seen / sizeof *seen) { seen[nseen].q = def.type; seen[nseen].n = def.tn; seen[nseen++].same = same; }
        }
    }
    def.type = type;
    def.tn = tn;
    return same;
}

static void use_hits(u32 f) {       // one per line. In other files the look of it has to do
    static u8 *c;
    static u32 ccap;
    struct src *x = &srcs[f];
    int st = 0, inner;
    if (f && (use.local || lang_for(paths.p + x->path) != lang)) return;
    if (!x->got) read_src(x);
    if (f && x->got == 2) return;
    const char *t = texts.p + x->at, *e = t + x->n, *l = t, *z;
    for (u32 o = 0; (o = next_name(t, o, x->n, def.q, def.n)) != NONE; o++) {
        for (; (z = eol(l, e)) < t + o; l = z + 1) st = hl(l, (u32)(z - l), st, NULL);
        u32 n = (u32)(z - l), op = o && t[o - 1] == '.' ? 1 : o > 1 && ((t[o - 2] == '-' && t[o - 1] == '>') || (t[o - 2] == ':' && t[o - 1] == ':')) ? 2 : 0;
        if (n >= ccap) c = grow(c, ccap = n + n / 2 + 256);
        hl(l, n, st, c);
        int col = c[t + o - l], k = defines(t, x->n, o, lang, &inner);
        if (col == COM || col == STR) continue;
        if (!f ? !same_name(o) : use.member ? !op && k < (def.tn ? 4 : 3) : op && lang->fl & PRE && t[o - 1] != ':') continue;
        add_hit(k > 1 ? 2 : 1, f, o, def.n, k > 1 ? INSYM : INUSE);
        o = (u32)(z - t);
    }
}

static void this_first(void) {      // puts this file in front of the others, even if it is not below the folder
    const char *base = strrchr(name, '/');
    struct stat st;
    u32 f = 0;
    base = base ? base + 1 : name;
    for (; f < nsrc; f++) {
        const char *p = paths.p + srcs[f].path, *b = strrchr(p, '/');
        if (!strcmp(b ? b + 1 : p, base) && !isnew && !stat(p, &st) && st.st_dev == disk.st_dev && st.st_ino == disk.st_ino) break;
    }
    if (f == nsrc) {
        char *cwd = getcwd(NULL, 0);
        size_t n = cwd ? strlen(cwd) : 0;
        base = n && !strncmp(name, cwd, n) && name[n] == '/' ? name + n + 1 : !strncmp(name, "./", 2) ? name + 2 : name;
        free(cwd);
        add_src(paths.n);
        sadd(&paths, base, strlen(base) + 1);
    }
    struct src x = { .path = srcs[f].path, .got = 2, .at = texts.n, .n = len(), .s0 = nsym };
    srcs[f] = srcs[0];
    sadd(&texts, span(0, len()), len());
    add_syms(texts.p + x.at, x.n, lang);
    x.s1 = nsym;
    srcs[0] = x;
}

static void text_hits(u32 f) {
    struct src *x = &srcs[f];
    if (exact) { if (exact == USES) use_hits(f); else def_hits(f); return; }
    if (!x->got) read_src(x);
    if (!nterm || !x->n) return;
    const char *path = paths.p + x->path, *s = texts.p + x->at, *e = s + x->n;
    u32 inpath = 0, lead = 0, best = 0;     // a term may also name the file. lead: the longest one that does not
    for (u32 t = 0; t < nterm; t++) if (seek(path, strlen(path), term[t].q, term[t].n, gofold)) inpath |= 1u << t;
    if (inpath == (1u << nterm) - 1) inpath = 0;
    for (u32 t = 0; t < nterm; t++) if (!(inpath >> t & 1) && term[t].n > best) { best = term[t].n; lead = t; }
    for (u32 i = x->s0; i < x->s1; i++) {
        const struct sym *y = &syms[i];
        u32 sum = 0, own = 0, t = 0, v = 1;
        for (; t < nterm && v; t++) {
            v = (y->mask & term[t].mask) == term[t].mask ? fuzzy(s + y->at, y->n, term[t].q, term[t].n, NULL) : 0;
            if (v) own = 1; else if (inpath >> t & 1) v = 100;
            sum += v;
        }
        if (v && own) add_hit(sum / nterm + 40, f, y->at, y->n, INSYM);
    }
    if (best < 2) return;
    for (const char *p = s; (p = seek(p, (size_t)(e - p), term[lead].q, best, gofold)); ) {
        if (nhits == HITS && hits[HITS - 1].score >= 310) return;
        const char *a = memrchr(s, '\n', (size_t)(p - s)), *b = memchr(p, '\n', (size_t)(e - p));
        a = a ? a + 1 : s;
        if (!b) b = e;
        u32 t = 0;
        while (t < nterm && (t == lead || inpath >> t & 1 || seek(a, (size_t)(b - a), term[t].q, term[t].n, gofold))) t++;
        int whole = (p == a || !isw(p[-1])) && (p + best == b || !isw(p[best]));
        if (t == nterm) add_hit(whole ? 310 : 250, f, (u32)(a - s), (u32)(b - a), INTEXT);
        if (b == e) return;
        p = b + 1;
    }
}

static int go_work(void) {
    long long end = now_ms() + 12;
    if (stale) name_hits();
    stale = 0;
    while (nextsrc < nsrc && now_ms() < end) { text_hits(nextsrc); nextsrc++; }
    static const char *const spin[] = { "⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏" };
    int more = nextsrc < nsrc;
    say("%s%u%s in %u files", !more ? "" : console ? "... " : spin[now_ms() / 80 % 10], nhits, nhits == HITS ? "+" : "", nsrc);
    return more;
}

static u32 hit_line(const struct hit *h) {
    u32 l = 1;
    const char *p = texts.p + srcs[h->src].at, *e = p + h->at;
    if (h->kind != INNAME) for (; (p = memchr(p, '\n', (size_t)(e - p))); p++) l++;
    return h->kind == INNAME ? 0 : l;
}

// The view from top to bottom: what is looked for, the hits, the place of the selected one.

static void draw_rule(int r, int which, const char *title, const char *right) {     // which: 0 top, 1 between, 2 bottom
    const char *base = strrchr(title, '/');
    u32 rw = *right ? width(right) + 2 : 0, end = (u32)cols - 2 - rw, x = 2, n = base ? (u32)(base - title) + 1 : 0;
    hue(0, (u32)cols);
    sputs(&row, corner(which, 0));
    sputs(&row, "─");
    if (*title && end > 12) {
        style("39");
        ink(DIM);
        sputs(&row, " ");
        x += 2 + puttail(&row, title, n, end - 10);
        sputs(&row, "\033[0;1m");
        x += putcells(&row, title + n, (u32)strlen(title + n), end - x);
        sputs(&row, " ");
    }
    put_line(x, end, (u32)cols);
    if (rw) { style("39"); ink(DIM); fmt(&row, " %s ", right); }
    hue((u32)cols - 1, (u32)cols);
    sputs(&row, "─");
    sputs(&row, corner(which, 1));
    flush_row(r);
}

static void put_size(str *o, const char *path) {    // SI units, rounded up, always 7 cells: "    5kB", "  3.1MB"
    static const char *const units[] = { "kB", "MB", "GB", "TB", "PB", "EB" }, *const *u;
    struct stat st;
    if (stat(path, &st) || !S_ISREG(st.st_mode)) { sputs(o, "       "); return; }
    unsigned long long t = ((unsigned long long)st.st_size + 99) / 100;     // tenths
    for (u = units; t > 9990; t = (t + 999) / 1000) u++;
    if (u > units && t < 100 && t % 10) fmt(o, "%*u.%u%s", 3, (u32)t / 10, (u32)t % 10, *u);
    else fmt(o, "%*u%s", 5, (u32)(t + 9) / 10, *u);
}

static void draw_hit(const struct hit *h, int on, u32 W) {     // what was found, on the right where it is
    static u8 c[512], mark[512];    // colour per byte, is it part of the match?
    static str where, end;
    static const char *const icons[][4] = { { "▪", "◆", "·", "≡" }, { "f", "d", "u", "t" } }, *const tint[] = { "75", "81", "213", "240" };
    const char *path = paths.p + srcs[h->src].path, *base = strrchr(path, '/'), *s = base ? base + 1 : path;
    u32 n = (u32)strlen(s), o = 0, on_ = 0;
    where.n = end.n = 0;
    if (h->kind == INNAME) { sadd(&where, path, (size_t)(s - path)); on_ = n; }
    else {
        const char *t = texts.p + srcs[h->src].at, *e = t + srcs[h->src].n, *a = t + h->at, *b = memchr(a, '\n', (size_t)(e - a)), *p;
        fmt(&where, "%s:%u", path, hit_line(h));
        if (!b) b = e;
        if (h->kind != INTEXT) { s = bol(t, a); if (a - s > 200) s = a - 40; }
        else { s = a; if ((p = seek(a, (size_t)(b - a), term[0].q, term[0].n, gofold)) && p - a > 200) s = p - 40; }
        while (s < b && (issp(*s) || ((u8)*s & 0xc0) == 0x80)) s++;
        n = (u32)(b - s);
        if (h->kind != INTEXT) { o = (u32)(a - s); on_ = h->n; }
    }
    if (n > sizeof c) for (n = sizeof c; n && ((u8)s[n] & 0xc0) == 0x80; ) n--;
    memset(c, DEF, n);
    memset(mark, 0, n);
    if (o + on_ > n) on_ = o < n ? n - o : 0;
    if (h->kind != INNAME) set_lang(lang_for(path));
    if (h->kind != INNAME && lang) hl(s, n, 0, c);
    for (u32 t = 0; t < nterm; t++) {
        if (h->kind != INTEXT) { if (on_) fuzzy(s + o, on_, term[t].q, term[t].n, mark + o); }
        else for (const char *p = s; (p = seek(p, (size_t)(s + n - p), term[t].q, term[t].n, gofold)); p += term[t].n) memset(mark + (p - s), 1, term[t].n);
    }
    for (u32 i = 0; i < n; i++) if (i && ((u8)s[i] & 0xc0) == 0x80) c[i] = c[i - 1]; else if (mark[i]) c[i] = MATCH;
    u32 sw = exact || W < 40 ? 0 : 7, lw = W < 24 ? 0 : puttail(&end, where.p, (u32)where.n, W / 2 - sw) + sw, room = W > lw + 7 ? W - lw - 7 : 0, w = 0;
    if (sw) put_size(&end, path);
    ground = on ? 237 : 0;
    style("39");
    ink(PINK);
    fmt(&row, "%s \033[38;5;%sm%s ", on ? "▌" : " ", tint[h->kind], icons[console][h->kind]);
    for (u32 i = 0, j; i < n && w < room; i = j) {
        char ch = s[i] == '\t' ? ' ' : s[i];
        for (j = i + 1; j < n && s[i] != '\t' && s[j] != '\t' && c[j] == c[i]; ) j++;
        set_attr(c[i]);
        u32 got = putcells(&row, ch == s[i] ? s + i : &ch, j - i, room - w);
        w += got;
        if (!got && j - i > 1) break;
    }
    style("39");
    ink(DIM);
    for (w += 4; w + lw + 1 < W; w++) sputs(&row, " ");
    sadd(&row, end.p, end.n);
    if (W > 4) sputs(&row, " ");
    ground = 0;
}

static void draw_preview(const struct hit *h, int from) {       // the lines around a hit, in rows from..rows
    static u8 *c;
    static u32 ccap;
    struct src *x = &srcs[h->src];
    if (!x->got) read_src(x);
    const char *path = paths.p + x->path, *t = texts.p + x->at, *e = t + x->n, *at = t + h->at, *p, *q;
    u32 line = hit_line(h), sa = 0, sb = 0, was = left, above = 0, tw0 = tw;
    if (h->kind == INNAME) { line = 1; at = t; }
    const char *hl0 = x->n ? bol(t, at) : t;    // the line of the hit
    if (h->kind == INSYM || h->kind == INUSE) { sa = (u32)(at - hl0); sb = sa + h->n; }
    if (h->kind == INTEXT && nterm && (q = seek(at, h->n, term[0].q, term[0].n, gofold))) { sa = (u32)(q - hl0); sb = sa + term[0].n; }
    for (p = hl0; p > t && above < (u32)(rows - from) / 3; above++) p = bol(t, p - 1);
    gw = 6;                                     // with the frame
    for (u32 v = line + (u32)rows; v >= 1000; v /= 10) gw++;
    u32 col = 0;
    tw = (u32)(cols - gw - 1);
    for (u32 i = 0; i < sb; ) i = adv(hl0, (u32)(e - hl0), i, &col);
    left = col > tw ? col - tw / 2 : 0;         // a match far to the right
    set_lang(lang_for(path));
    hotsel = 1;
    int st = 0;
    if (lang && multi)                          // comments and strings that are still open; far enough back will do
        for (const char *s = p - t > 1 << 18 ? bol(t, p - (1 << 18)) : t; s < p; s = q + 1) {
            q = memchr(s, '\n', (size_t)(p - s));
            st = hl(s, (u32)(q - s), st, NULL);
        }
    for (u32 l = line - above; from < rows; l++) {
        side(0, 0);
        if (p < e) {
            q = memchr(p, '\n', (size_t)(e - p));
            if (!q) q = e;
            u32 n = (u32)(q - p);
            int here = l == line && h->kind != INNAME;
            if (n && p[n - 1] == '\r') n--;
            if (n >= ccap) c = grow(c, ccap = n + n / 2 + 256);
            if (lang) st = hl(p, n, st, c);
            if (here) {
                ground = 236;
                style("39");
                for (int i = 2; i < cols; i++) sputs(&row, " ");
                sputs(&row, "\033[2G");
            }
            style(here ? "1" : "39");
            fmt(&row, "\033[38;5;%um%*u  ", here ? tone(HOT) : grey(240), (u32)gw - 3, l);
            style("39");
            draw_text(p, n, &(struct vrow){ .e = n }, lang ? c : NULL, l == line ? sa : 0, l == line ? sb : 0);
            ground = 0;
            p = q + 1;
        }
        side((u32)cols - 1, 0);
        flush_row(from++);
    }
    left = was;
    tw = tw0;
    hotsel = 0;
}

static void draw_hits(void) {
    static str t;
    const struct lang *mine = lang;
    u32 R = (u32)rows, box = R >= 5 && cols >= 30, W = (u32)cols - 2 * box, split = box && R >= 13, px, thumb = 0, at = 0;
    hitat = box ? 3 : 1;
    hitrows = box ? R - 3 : R;
    if (split) hitrows = (hitrows - 1) / 2;     // the rest is for the preview
    if (pick < hittop) hittop = pick;
    if (pick >= hittop + hitrows) hittop = pick - hitrows + 1;
    if (nhits > hitrows) {
        thumb = hitrows * hitrows / nhits + 1;
        at = hittop * (hitrows - thumb) / (nhits - hitrows);
    }
    sputs(&out, "\033[?2026h\033[?25l");
    if (box) {
        t.n = 0;
        sadd(&t, prlabel, strlen(prlabel) - 2);     // without the colon
        sadd(&t, "", 1);
        draw_rule(0, 0, t.p, "");
        side(0, 0);
        style("1");
        ink(PINK);
        fmt(&row, " %s \033[39m", console ? ">" : "❯");
        u32 mw = width(msg);
        if (mw + 20 > W) mw = 0;
        px = 5 + puttail(&row, goq.p, (u32)goq.n, W - 5 - mw);
        if (mw) { style("39"); ink(DIM); fmt(&row, "\033[%uG%s", (u32)cols - mw - 1, msg); }
        side((u32)cols - 1, 0);
        flush_row(1);
        t.n = 0;
        if (nhits) fmt(&t, "%u/%u", pick + 1, nhits);
        sadd(&t, "", 1);
        draw_rule(2, 1, "", t.p);
    } else {
        px = draw_status(0);
        flush_row(0);
    }
    for (u32 r = 0; r < hitrows; r++) {
        if (box) side(0, 0);
        if (hittop + r < nhits) draw_hit(&hits[hittop + r], hittop + r == pick, W);
        else if (!r && nextsrc == nsrc) { ink(DIM); sputs(&row, "    Nothing found"); }
        if (box) side((u32)cols - 1, r - at < thumb);
        flush_row((int)(hitat + r));
    }
    if (split) {
        int r = (int)(hitat + hitrows);
        draw_rule(r, 1, nhits ? paths.p + srcs[hits[pick].src].path : "", "");
        if (nhits) draw_preview(&hits[pick], r + 1);
        else for (r++; r < rows; r++) { side(0, 0); side((u32)cols - 1, 0); flush_row(r); }
    }
    if (box) draw_rule(rows, 2, "", "↑↓ Choose  Enter Open  Esc Close");
    if (lang != mine) set_lang(mine);
    fmt(&out, "\033[0m\033[%u;%uH\033[?25h\033[?2026l", box ? 2 : 1, px);
    wall(1, out.p, out.n);
    out.n = 0;
}

static void drop_files(void) {
    if (gitfd >= 0) { kill(gitpid, SIGTERM); git_end(); }
    free(paths.p); free(texts.p); free(srcs); free(syms);
    paths = texts = (str){ 0 };
    srcs = NULL;
    syms = NULL;
    nsrc = csrc = nsym = csym = nhits = 0;
}

static void jump_to(u32 from, u32 to) {
    if (nback == sizeof back / sizeof *back) memmove(back, back + 1, --nback * sizeof *back);
    back[nback++] = from;
    go(to, 0);
    say("Esc leads back");
}

static int go_to(int defs) {        // defs: what exact gets, 0: there are none
    static str path, where;
    u32 a, b;
    int fresh = 1, jump = 0, none = 0;
    goq.n = 0;
    exact = defs;
    if (exact) sadd(&goq, def.q, def.n);
    else if (selrange(&a, &b) && b - a < 200 && !memchr(span(a, b), '\n', b - a)) sadd(&goq, span(a, b), b - a);
    list_start();
    while (list_files(1)) ;
    if (exact == USES) this_first();
    pr = &goq;
    prlabel = exact == USES ? "Usages: " : exact ? "Definition: " : "Go to: ";
    listing = stale = 1;
    if (exact) {                    // a list only if it takes long or there is a choice
        for (int i = 0, more = 1; more; i++) {
            more = go_work();
            if (more && poll(&(struct pollfd){ 0, POLLIN, 0 }, 1, 0)) break;
            if (more && i > 10) draw();
        }
        none = !nhits && nextsrc == nsrc;
        jump = exact != USES && nextsrc == nsrc && nhits && (nhits == 1 || hits[0].score > hits[1].score);
    }
    idle = go_work;
    while (!jump && !none) {
        int k = key();
        u32 page = hitrows, end = nhits ? nhits - 1 : 0;
        if (k == K_ESC || k == C('q') || k == C('c') || k == C('p')) break;
        if (k == '\r' || k == '\n') {
            if (stale) while (go_work()) ;
            jump = nhits > 0;
        } else if (k == K_UP) pick -= pick > 0;
        else if (k == K_DOWN) pick += pick < end;
        else if (k == K_PGUP) pick = pick > page ? pick - page : 0;
        else if (k == K_PGDN) pick = pick + page < end ? pick + page : end;
        else if (k == K_MOUSE) {
            if (mb & 64) pick = mb & 1 ? (pick + 3 < end ? pick + 3 : end) : pick > 3 ? pick - 3 : 0;
            else if (mup && !(mb & 3) && (u32)my - 1 - hitat < hitrows && hittop + (u32)my - 1 - hitat < nhits) {
                u32 to = hittop + (u32)my - 1 - hitat;
                jump = to == pick;              // the first click shows it, the next one goes there
                pick = to;
            }
        } else {
            if (fresh && goq.n && (k == K_TEXT || k == K_PASTE || k == 0x7f)) { goq.n = 0; stale = 1; }
            if (prkey(k)) { stale = 1; exact = 0; prlabel = "Go to: "; }
            fresh = 0;
        }
    }
    u32 to = jump && hits[pick].kind != INTEXT && hits[pick].kind != INNAME && srcs[hits[pick].src].got == 2 ? hits[pick].at : NONE;
    if (jump) {
        path.n = where.n = 0;
        sputs(&path, "./");
        sputs(&path, paths.p + srcs[hits[pick].src].path);
        sadd(&path, "", 1);
        fmt(&where, "+%u", hit_line(&hits[pick]));
        sadd(&where, "", 1);
    }
    pr = NULL;
    idle = NULL;
    listing = 0;
    d0 = 0;
    d1 = UINT32_MAX;                // draw the text again
    msg = "";
    drop_files();
    if (to != NONE) jump_to(cur, to); else if (jump) open_file(path.p, where.p);
    return !none;
}

static u32 name_at(u32 p) {         // makes it def, returns where it starts
    u32 a = p, e = p;
    while (a && isw(at(a - 1))) a--;
    while (e < len() && isw(at(e))) e++;
    gap_to(len());
    if (a == e || (buf[a] >= '0' && buf[a] <= '9') || word(&words, buf + a, e - a, lang->fl & NOCASE) == KEY) { say("No name here"); return NONE; }
    memset(&def, 0, sizeof def);
    def.q = buf + a;
    def.n = e - a;
    return a;
}

static void usages(u32 p) {         // of the name at p
    u32 a = name_at(p), op, to = NONE, n = len();
    int how = 0, k = 0, inner;
    if (a == NONE) return;
    if ((op = op_at(a))) type_of(a - op); else to = scope_def(a);
    if (to == NONE) {
        to = file_def(a, &how);
        if (how < (def.tn ? 4 : 3)) to = NONE;
    }
    use.def = to;
    use.local = use.member = 0;
    if (to != NONE) {
        def.member = 0;
        k = defines(buf, n, to, lang, &inner);
        def.member = 1;
        // a value given at the start of a line is no member
        use.member = defines(buf, n, to, lang, &inner) > 2 && (lang->bo || to != lstart(lineof(to)));
        use.local = !use.member && k < 3;
    } else use.member = op && (def.tn || lang->fl & PRE) && at(a - 1) != ':';
    if (use.member && !def.tn && to != NONE) {      // the struct or class that it is in
        const char *s = buf + to, *l = bol(buf, s), *x = s, *h;
        int d = 0;
        while (x > l && (*--x != '{' || d)) d += *x == '}' ? 1 : *x == '{' ? -1 : 0;
        if (owner(buf, s, x < s && *x == '{' && !d ? x : NULL, lang, &h) == FIELDS) def.tn = block_name(buf, n, h, lang, &def.type);
    }
    def.member = use.member;
    if (!go_to(USES)) say("Nothing found");
}

static void definition(u32 p) {     // of the name at p, or where it is used if it is that
    static str s;
    u32 a = name_at(p), op, to = NONE;
    int how = 0;
    if (a == NONE) return;
    op = op_at(a);
    s.n = 0;
    sadd(&s, def.q, def.n);
    sadd(&s, "", 1);
    if (op) type_of(a - op); else to = scope_def(a);
    if (to == NONE) {
        to = file_def(a, &how);
        if (how < (def.tn ? 4 : 3) && go_to(how + 1)) return;
    }
    if (to == NONE) say("No definition of %s found", s.p);
    else if (to == a) usages(p);
    else jump_to(p, to);
}

// ---- completion ------------------------------------------------------------
//
// The names are collected once when the list opens and only filtered while typing. Behind a . they
// are the members of the type that type_of() guesses, else the words of the file and what the other
// files define. Those are read while no key comes, like for ^P.

#define MAXCAND 40000
#define NCANDTAB 65536

static struct cand { u32 at, n, rank; } *cand;      // name in candt
static str candt, typen;            // typen: the type whose members are looked for
static u32 candtab[NCANDTAB], ncand, ccand;         // hash table of cand[], + 1
static int far;                     // still to do: 3 all of it, 1 list the other files, 2 read them

static void add_name(const char *s, u32 n, u32 rank) {
    if (n - 1 > 98 || (*s >= '0' && *s <= '9') || ncand == MAXCAND) return;
    u32 h = hash(s, n), id;
    for (; (id = candtab[h % NCANDTAB]); h++) {
        struct cand *c = &cand[id - 1];
        if (c->n != n || memcmp(candt.p + c->at, s, n)) continue;
        if (c->rank < rank) c->rank = rank;
        return;
    }
    if (ncand == ccand) cand = grow(cand, (ccand = ccand * 2 + 256) * sizeof *cand);
    cand[ncand++] = (struct cand){ (u32)candt.n, n, rank };
    candtab[h % NCANDTAB] = ncand;
    sadd(&candt, s, n);
}

static void add_members(const char *t, u32 n, const char *p, const char *e, const struct lang *g, int one) {   // of the block p..e is in. one: all in one line
    int inner, d = 0;
    for (const char *w; p < e; p = w > p ? w : p + 1) {
        d += one && *p == '{' ? 1 : one && *p == '}' ? -1 : 0;
        for (w = p; w < e && isw(*w); ) w++;
        if (w == p || d) continue;
        def.q = p;
        def.n = (u32)(w - p);
        int k = defines(t, n, (u32)(p - t), g, &inner);
        if ((k > 1 || (k == 1 && !g->bo)) && (one || !inner) && !has(p, def.n, 0, "__")) add_name(p, def.n, 250);
    }
}

// What the type typen has in this text.
static void members(const char *t, u32 n, const struct lang *g) {
    const char *end = t + n, *h, *s;
    memset(&def, 0, sizeof def);
    def.member = 1;
    for (u32 o = 0, m = (u32)typen.n; (o = next_name(t, o, n, typen.p, m)) != NONE; o += m) {
        const char *a = bol(t, t + o), *e = eol(t + o, end), *b = skip(a, e, " \t"), *open = a, *x, *z;
        if (e - a > DEFLINE) continue;
        if (g->fl & USETAB && has(b, (u32)(e - b), 0, "func (") && (x = memchr(t + o, ')', (size_t)(e - t - o)))) {      // func (x *T) name(
            for (z = x = skip(x + 1, e, " "); z < e && isw(*z); ) z++;
            add_name(x, (u32)(z - x), 250);
            continue;
        }
        size_t in = (size_t)(b - a), in1 = 0;
        if (b < e && *b == '}') for (int up = 5000; a > t && up; up--) {       // } T; ends what began above
            e = a - 1;
            a = bol(t, e);
            b = skip(a, e, " \t");
            if (b < e && !strchr("{#", *b) && (size_t)(b - a) <= in) break;
        }
        for (open = a; open < e; open++) {
            if (!(open = memchr(open, '{', (size_t)(e - open)))) open = e;
            if (owner(t, a, open, g, &h) == PLAIN || block_name(t, n, h, g, &s) != m || memcmp(s, typen.p, m)) continue;
            int d = 0;
            for (x = open; x < e; x++) if (*x == '{') d++; else if (*x == '}' && !--d) break;
            if (x < e) { add_members(t, n, open + 1, x, g, 1); break; }
            for (int more = 20000; e < end && more; more--) {
                a = e + 1;
                e = eol(a, end);
                b = skip(a, e, " \t");
                size_t col = (size_t)(b - a);
                if (b == e || *b == '#' || (*b == '{' && col <= in)) continue;
                if (col <= in) break;
                if (g->bo && e[-1] == ':') continue;       // public:
                if (!in1) in1 = col;
                if (col == in1) add_members(t, n, b, e, g, 0);
                else if (has(b, (u32)(e - b), 0, "self.") || has(b, (u32)(e - b), 0, "this.")) {
                    for (z = b + 5; z < e && isw(*z); ) z++;
                    x = skip(z, e, " ");
                    if (x < e && (*x == ':' || (*x == '=' && (x + 1 == e || x[1] != '=')))) add_name(b + 5, (u32)(z - b) - 5, 250);
                }
            }
            break;
        }
    }
}

static void file_names(void) {      // the words of this file, not those in comments and strings. The close ones come first
    u32 at = pop.from, first = lineof(at > 500000 ? at - 500000 : 0), last = lineof(len() - at > 500000 ? at + 500000 : len());
    for (u32 l = first; l <= last; l++) {
        u32 a = lstart(l), n = lend(l) - a, e;
        if (n > 20000) continue;
        states(l);
        const char *s = buf + a;
        const u8 *c = colours(l, s, n);
        for (u32 i = 0; i < n; i = e) {
            for (e = i; e < n && isw(s[e]); ) e++;
            if (e == i) { e++; continue; }
            u32 d = a + i > at ? a + i - at : at - a - i, r = 200;
            while (d >>= 1) r -= 6;
            if ((c[i] & 7) != COM && (c[i] & 7) != STR && a + i != at) add_name(s + i, e - i, r);
        }
    }
    for (u32 i = 0; i < NWORDS; i++) if (words.e[i].n > 2) add_name(words.e[i].w, words.e[i].n, 40);
}

static void gather(void) {     // what could stand at pop.from
    u32 op = op_at(pop.from), p = pop.from - op, w = p, m;
    ncand = 0;
    far = 0;
    candt.n = typen.n = 0;
    memset(candtab, 0, sizeof candtab);
    memset(&def, 0, sizeof def);
    gap_to(len());
    if (!op) { file_names(); far = 1; return; }
    if (type_of(p)) sadd(&typen, def.type, def.tn);
    if (typen.n) { members(buf, len(), lang); far = !ncand; }
    if (ncand) return;
    while (w && isw(buf[w - 1])) w--;
    for (u32 o = 0; (m = p - w) && (o = next_name(buf, o, len(), buf + w, m)) != NONE; o += m) {      // what else is behind the same name
        u32 a = o + m, e;
        if (a + op > len() || memcmp(buf + a, buf + p, op) || a == p) continue;
        for (e = a += op; e < len() && isw(buf[e]); ) e++;
        add_name(buf + a, e - a, 100);
    }
    if (pop.asked && !ncand && !far) file_names();
}

static void filter(void) {          // what of it fits what was typed
    static u32 score[POPN];
    u32 m = cur - pop.from, keep = pop.n && pop.moved ? pop.id[pop.pick] : NONE;
    const char *q = span(pop.from, cur);
    pop.n = pop.pick = pop.w = 0;
    gofold = folds(q, m);
    for (u32 i = 0; i < ncand; i++) {
        const struct cand *c = &cand[i];
        u32 v = m ? fuzzy(candt.p + c->at, c->n, q, m, NULL) : 701, j;
        if (m < 3 ? v <= 700 : !v) continue;        // over 700: it begins like that, over 900: that is it
        v = (v > 900 ? 2000 : v > 700 ? 1000 : v) + c->rank;
        if (pop.n == POPN && v <= score[POPN - 1]) continue;
        for (j = pop.n < POPN ? pop.n++ : POPN - 1; j && score[j - 1] < v; j--) { score[j] = score[j - 1]; pop.id[j] = pop.id[j - 1]; }
        score[j] = v;
        pop.id[j] = i;
    }
    if (pop.n == 1 && score[0] >= 2000) pop.n = 0;  // it is there already
    for (u32 i = 0; i < pop.n; i++) {
        static str t;
        const struct cand *c = &cand[pop.id[i]];
        t.n = 0;
        u32 w = putcells(&t, candt.p + c->at, c->n, 50) + 2;
        if (w > pop.w) pop.w = w;
        if (pop.id[i] == keep) pop.pick = i;
    }
}

static void draw_name(u32 r) {      // or the edge above or below them
    u32 box = (u32)pop.box, full = pop.w + 2 * box, w = pop.w > 2 ? pop.w - 2 : 0, i = pop.top + r - box, thumb = 0, at = 0;
    if (box && (!r || r > pop.rows)) { box_edge(pop.x - 1, full, r ? 2 : 0); return; }
    const struct cand *c = &cand[pop.id[i]];
    if (box) box_begin(pop.x - 1, full, i == pop.pick);
    else fmt(&row, "\033[%uG\033[0;48;5;%um ", pop.x + 1, grey(i == pop.pick ? 241 : 237));
    for (w -= putcells(&row, candt.p + c->at, c->n, w); w; w--) sputs(&row, " ");
    sputs(&row, " ");
    if (pop.n > pop.rows) {
        thumb = pop.rows * pop.rows / pop.n + 1;
        at = pop.top * (pop.rows - thumb) / (pop.n - pop.rows);
    }
    if (box) box_end(full, r - 1 - at < thumb);
}

static int find_names(void) {       // works while no key comes, so pasted text does not open the list. 1: there is more
    long long end = now_ms() + 12;
    if (far == 3) {
        gather();
        filter();
        if (far) list_start();
        if (pop.asked) say(pop.n || far ? "Tab Take  ↑↓ Choose  Esc Close" : "Nothing to complete");
        return far;
    }
    if (far == 1) { if (list_files(0)) return 1; far = 2; nextsrc = 0; }
    if (!far) return 0;
    for (; nextsrc < nsrc && now_ms() < end; nextsrc++) {
        struct src *x = &srcs[nextsrc];
        const char *path = paths.p + x->path, *base = strrchr(path, '/'), *t;
        if (lang_for(path) != lang) continue;
        read_src(x);
        t = texts.p + x->at;
        base = base ? base + 1 : path;
        if (x->got == 1 && x->n && typen.n) members(t, x->n, lang);
        if (x->got == 1 && (!typen.n || (!strncmp(base, typen.p, typen.n) && base[typen.n] == '.')))      // or x is a module
            for (u32 i = x->s0; i < x->s1; i++) {
                const char *s = t + syms[i].at, *b = bol(t, s);
                if (*b != ' ' && *b != '\t') add_name(s, syms[i].n, 60);
            }
        texts.n = nsym = 0;
    }
    if (nextsrc == nsrc) far = 0;
    filter();
    if (!far && !pop.n && pop.asked) say("Nothing to complete");
    return far;
}

static int member_typed(void) {     // is there a . behind a name in front of the cursor, not in a comment or a string?
    u32 op = op_at(cur), l = lineof(cur), a = lstart(l), n = lend(l) - a, p = cur - op;
    if (!code() || !op || p <= a || n > 20000 || !(isw(at(p - 1)) || strchr(")]?", at(p - 1)))) return 0;
    states(l);
    int c = colours(l, span(a, a + n), n)[cur - a - 1] & 7;
    return c != COM && c != STR;
}

static int handle(int k);

static int complete(int asked) {    // the list at the cursor. The key that ends it is not lost: 0 quit
    int k = 0, take = 0, pass = 0, open;
    sel = 0;
    memset(&pop, 0, sizeof pop);
    pop.asked = asked;
    for (pop.from = cur; pop.from && isw(at(pop.from - 1)); ) pop.from--;
    far = 3;
    idle = find_names;
    while (!take && !pass && (pop.n || far)) {
        u32 i = 0;
        follow = 1;
        k = key();
        if (k == K_TEXT) while (i < kn && isw(kt[i])) i++;
        if (k == K_TEXT && i == kn) { put(kt, kn, TYPE); filter(); }
        else if (k == 0x7f && cur > pop.from) { backspace(); filter(); }
        else if (pop.n && (k == K_UP || k == K_DOWN)) {
            pop.pick = (pop.pick + (k == K_UP ? pop.n - 1 : 1)) % pop.n;
            pop.moved = 1;
        } else if (pop.n && k == K_MOUSE && !mup && !(mb & 99) && (u32)(my - 1 - bar) - pop.row < pop.rows && (u32)mx - 1 - pop.x < pop.w) {
            pop.pick = pop.top + (u32)(my - 1 - bar) - pop.row;
            take = 1;
        } else if (pop.n && (k == '\t' || ((k == '\r' || k == '\n') && (asked || pop.moved || cur > pop.from)))) {
            const struct cand *c = &cand[pop.id[pop.pick]];     // Enter behind a complete name is just that
            take = k == '\t' || c->n != cur - pop.from || memcmp(candt.p + c->at, span(pop.from, cur), c->n);
            pass = !take;
        } else pass = 1;
    }
    open = pop.n > 0;
    if (open) msg = "";
    if (take) replace(pop.from, cur, candt.p + cand[pop.id[pop.pick]].at, cand[pop.id[pop.pick]].n, OTHER);
    pop.n = 0;
    idle = NULL;
    drop_files();
    return pass && !(open && k == K_ESC) ? handle(k) : 1;
}

static void mouse(void) {
    static long long last;
    static u32 lastp;
    static int clicks, down, grab;
    static u32 grabtop;
    u32 l = top, k = topk;
    int y = my - bar;
    if (mb & 64) { move_rows(&top, &topk, mb & 1 ? 3 : -3); return; }
    long x = (long)mx - 1 - gw + (long)left;
    u32 p = move_rows(&l, &k, y > 0 ? y - 1 : 0) ? offat(l, k, x > 0 ? (u32)x : 0) : len();
    if (mup) {
        char *u = down == 2 ? link_at(p) : NULL;
        int follows = down == 2 && code();
        down = 0;
        if (u) open_link(u); else if (follows) { follow = 1; definition(p); }
        return;
    }
    if ((mb & 3) != 0 || (!(mb & 32) && y > rows)) return;
    long n = nlines(), R = rows;
    if (mb & 32 && down == 3) {     // the marked part of the map stays under the mouse
        long to = (long)grabtop + (y - grab) * ((n + 3) / 4 > R ? n - R : 4 * (R - R / 4)) / (R - R / 4);
        top = (u32)(to < 0 ? 0 : to < n ? to : n - 1);
        topk = 0;
        return;
    }
    if (!(mb & 32) && mapw && mx > cols - mapw) {
        long to = ((long)maptop + y - 1) * 4;
        if (to + 3 < (long)top || to > (long)maplast) {
            top = (u32)(to < n ? to : n - 1);
            topk = 0;
            move_rows(&top, &topk, -(R / 2));
        }
        grabtop = top;
        grab = y;
        down = 3;
        return;
    }
    want = -1;
    if (mb & 32) {
        if (down != 1) return;
        follow = 1;
        if (p != cur) { if (!sel) { anchor = cur; sel = 1; } cur = p; }
        if (y >= rows) move_rows(&top, &topk, 1);
        else if (y <= 1) move_rows(&top, &topk, -1);
        return;
    }
    if (mb & 16 && (code() || link_at(p))) { down = 2; return; }    // Ctrl: opens when released
    long long t = now_ms();
    clicks = t - last < 400 && p == lastp ? clicks % 3 + 1 : 1;
    last = t;
    lastp = p;
    down = 1;
    cur = anchor = p;
    sel = 0;
    if (clicks == 2) {
        while (anchor && isw(at(anchor - 1))) anchor--;
        while (cur < len() && isw(at(cur))) cur++;
        sel = 1;
    } else if (clicks == 3) {
        l = lineof(p);
        anchor = lstart(l);
        cur = l + 1 < nlines() ? lstart(l + 1) : len();
        sel = 1;
    }
}

static int title_hit(void) {        // the title under the mouse, -1: none
    for (int m = 0; m < MENUS; m++) if (offered(m, 0) && (u32)mx - 1 - title_at(m) < strlen(menus[m][0].name) + 1) return m;
    return -1;
}

static int letter_of(const char *name) { return strchr(name, '&')[1] | 32; }

static int choose(int m) {          // opens the menu m, returns the key of what was chosen or that ended it, 0: none
    int k = 0;
    menu = m;
    entry = nth_entry(0);
    while (!k) {
        int to = -1, was = entry, i;
        k = key();
        if (k == K_UP || k == K_DOWN) {
            do entry = (entry + (k == K_UP ? ENTRIES - 1 : 1)) % ENTRIES; while (!entry || !offered(menu, entry));
            k = 0;
        } else if (k == K_LEFT || k == K_RIGHT) {
            for (to = menu; to = (to + (k == K_LEFT ? MENUS - 1 : 1)) % MENUS, !offered(to, 0); ) ;
            k = 0;
        } else if (k == '\r' || k == '\n') k = menus[menu][entry].k;
        else if (k == K_ESC || k == K_F10) break;
        else if (k == K_TEXT || k & ALT) {
            int c = (k & ALT ? k & 0xff : kt[0]) | 32;
            for (i = 0; i < MENUS; i++) if (k & ALT && offered(i, 0) && letter_of(menus[i][0].name) == c) to = i;
            for (i = 1; i < ENTRIES && to < 0; i++) if (offered(menu, i) && letter_of(menus[menu][i].name) == c) break;
            k = to < 0 && i < ENTRIES ? menus[menu][i].k : 0;
        } else if (k == K_MOUSE) {
            u32 x, w = menu_box(&x);
            k = 0;
            i = (u32)mx - 1 - x < w && my > 2 ? nth_entry((u32)my - 3) : 0;
            if (mb & 64 || (mb & 3 && !mup)) continue;
            if (i) { entry = i; if (mup) k = menus[menu][i].k; }
            else if (my == 1 && !mup) { to = title_hit(); if (to == menu && !(mb & 32)) break; }
            if (!i && to < 0 && !mup && !(mb & 32)) break;
            if (to == menu) { to = -1; entry = was; }
        }
        if (to >= 0) { menu = to; entry = nth_entry(0); }
    }
    menu = -1;
    return k == K_ESC || k == K_F10 ? 0 : k;
}

static int leave(void) {
    if (!modified()) return 1;
    int r = ask("Save changes? (y)es  (n)o  (Esc) back");
    return r == 'n' || (r == 'y' && save());
}

static int handle(int k) {          // 0: quit
    int m = k & (SHIFT | ALT | CTRL), b = k & ~(SHIFT | ALT | CTRL);
    u32 l = lineof(cur), x, y;
    char *u;
    if (k == K_NONE) return 1;
    msg = "";
    follow = b != K_MOUSE;
    if (m & ALT || b == K_F10 || (b == K_MOUSE && bar && my == 1 && !mup && !(mb & 96))) {
        int t = b == K_F10 ? 0 : b == K_MOUSE ? title_hit() : -1;
        for (int i = 0; m & ALT && i < MENUS; i++) if (offered(i, 0) && letter_of(menus[i][0].name) == b) t = i;
        k = bar && t >= 0 ? choose(t) : 0;
        return k ? handle(k) : 1;
    }
    switch (b) {
    case K_TEXT: put(kt, kn, TYPE); if (member_typed()) return complete(0); break;
    case K_PASTE: put(kt, fix_newlines(kt, kn), OTHER); break;
    case K_MOUSE: mouse(); break;
    case K_ESC:
        if (selrange(&x, &y)) sel = 0; else if (nback) go(back[--nback], 0); else return !leave();
        break;
    case K_UP: vert(-1, k); break;
    case K_DOWN: vert(1, k); break;
    case K_PGUP: move_rows(&top, &topk, 1 - rows); vert(1 - rows, k); break;
    case K_PGDN:
        x = top;
        y = topk;
        if (move_rows(&x, &y, rows)) move_rows(&top, &topk, rows - 1);
        vert(rows - 1, k);
        break;
    case K_LEFT:
        if (selrange(&x, &y) && !(m & SHIFT)) go(x, 0); else go(m & CTRL ? wordl(cur) : prevc(cur), k);
        break;
    case K_RIGHT:
        if (selrange(&x, &y) && !(m & SHIFT)) go(y, 0); else go(m & CTRL ? wordr(cur) : nextc(cur), k);
        break;
    case K_HOME:
        x = lstart(l);
        if (m & CTRL) { go(0, k); break; }
        for (y = x; y < lend(l) && issp(at(y)); ) y++;
        go(cur == y ? x : y, k);
        break;
    case K_END: go(m & CTRL ? len() : lend(l), k); break;
    case K_DEL: rub(cur, m & CTRL ? wordr(cur) : nextc(cur), FWD); break;
    case 0x7f: backspace(); break;
    case C('h'): rub(wordl(cur), cur, BACK); break;
    case '\r': case '\n': newline(); break;
    case '\t': tab(); break;
    case K_BTAB: indent(1); break;
    case C('s'): save(); break;
    case C('q'): return !leave();
    case C('z'): if (!undo()) say("Nothing to undo"); break;
    case C('y'): if (!redo()) say("Nothing to redo"); break;
    case C('c'): copy(0); break;
    case C('x'): copy(1); break;
    case C('v'): paste(); break;
    case C('a'): anchor = 0; cur = len(); sel = 1; follow = 0; break;
    case C('f'): search(); break;
    case C('g'): ask_line(); break;
    case C('p'): go_to(0); break;
    case C('w'):
        wrap = !wrap;
        want = -1;
        d0 = 0;
        d1 = UINT32_MAX;
        say(wrap ? "Long lines are wrapped" : "Long lines are not wrapped");
        break;
    case C(' '): if (code()) return complete(1); break;
    case C('u'): if (code()) usages(cur); break;
    case C('o'): if ((u = cur_link())) open_link(u); else if (code()) definition(cur); else say("No link here"); break;
    }
    return 1;
}

#ifndef CANO_TEST
#ifndef VERSION
#define VERSION "dev"
#endif

int main(int argc, char **argv) {
    static const char usage[] = "cano [+LINE | +#HEADING] [FILE | FILE:LINE]\n", version[] = "cano " VERSION "\n";
    u32 line = 0;
    int i = 1;
    if (i < argc && (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help"))) return wall(1, usage, sizeof usage - 1) != 0;
    if (i < argc && !strcmp(argv[i], "--version")) return wall(1, version, sizeof version - 1) != 0;
    const char *id = "";
    if (i < argc && argv[i][0] == '+') {
        if (argv[i][1] == '#') id = argv[i] + 2; else line = (u32)strtoul(argv[i] + 1, NULL, 10);
        i++;
    }
    if (i < argc && !strcmp(argv[i], "--")) i++;
    if (argc - i > 1) { wall(2, usage, sizeof usage - 1); return 2; }
    if (i < argc) {
        name = argv[i];
        char *c = strrchr(name, ':'), *e;
        if (c && c > name && access(name, F_OK)) {
            unsigned long v = strtoul(c + 1, &e, 10);
            *c = 0;
            if (c[1] && !*e && !access(name, F_OK)) line = (u32)v; else *c = ':';
        }
    }
    load();
    term_init();
    title();
    if (line) goto_line(line);
    if (*id && lang) heading(id);
    while (handle(key())) ;
    restore();
    return 0;
}
#endif
