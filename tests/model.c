// Random edits against a naive model: text, line index, undo/redo, highlighter state.
#define CANO_TEST
#include "../cano.c"

#define CHECK(x) do { if (!(x)) { printf("seed %u step %d: %s\n", seed, i, #x); return 1; } } while (0)

static u32 rnd(u32 n) { return (u32)rand() % n; }
static char *snap(u32 *n) { *n = len(); char *p = malloc(*n + 1u); memcpy(p, span(0, *n), *n); return p; }

static u32 slow_rowend(const char *s, u32 n, u32 i, u32 *col, u32 in) {
    u32 end = *col + (tw > 1 ? tw - 1 : 1), c = *col + in, best = i, bc = c, j;
    for (u32 a = i, blank, text = 0; i < n; i = j) {
        u32 c2 = c;
        blank = s[i] == ' ' || s[i] == '\t';
        j = adv(s, n, i, &c2);
        if (i > a && (blank ? c : c2) > end) { *col = best > a ? bc : c; return best > a ? best : i; }
        c = c2;
        if (!blank) text = 1; else if (text) { best = j; bc = c; }
    }
    return n;
}

int main(void) {
    static const char *const bits[] = {
        "a", "rb", " ", "    ", "word", "\n", "\n\n", "\"", "'", "`", "/*", "*/", "//", "#", "\"\"\"", "'''", "r#\"", "\"#", "<!--", "-->",
        "<a b=", ">", "--[[", "]]", "\\", "$x", "${y}", "0x1f", "ä", "\xff", "👍🏽", "\t", "key: ", "k = ", "[s]", "- ", "```", "**b**", "[t](u)", "*", "**", "_", "[", "](", ")", "http://a.b/c",
    };
    for (unsigned seed = 0; seed < 400; seed++) {
        srand(seed);
        load();
        lang = seed % (NLANG + 1) ? &langs[seed % (NLANG + 1) - 1] : NULL;
        if (lang) {
            // same table setup as when a file is opened
            char ext[32];
            sscanf(lang->names, "%31s", ext);
            pick_lang(ext);
        }
        nops = uidx = saved = 0;
        udata.n = 0;
        cur = 0;
        static struct { char *p; u32 n; } hist[2000];
        int nh = 1, at_h = 0, i = 0;
        hist[0].p = snap(&hist[0].n);
        for (i = 0; i < 300; i++) {
            u32 what = rnd(10);
            if (what < 7) {
                u32 p = rnd(4) ? (cur <= len() ? cur : len()) : rnd(len() + 1), dn = rnd(3) ? 0 : rnd(20);
                if (dn > len() - p) dn = len() - p;
                char s[256] = "";
                for (u32 k = rnd(4); k; k--) strcat(s, bits[rnd(sizeof bits / sizeof *bits)]);
                if (!dn && !*s) continue;
                step(OTHER);
                change(p, dn, s, (u32)strlen(s));
                cur = p + (u32)strlen(s);
                char *old = hist[at_h].p;
                u32 on = hist[at_h].n, sn = (u32)strlen(s);
                for (int k = at_h + 1; k < nh; k++) free(hist[k].p);
                char *m = malloc(on - dn + sn + 1u);
                memcpy(m, old, p); memcpy(m + p, s, sn); memcpy(m + p + sn, old + p + dn, on - p - dn);
                nh = ++at_h + 1;
                hist[at_h].p = m;
                hist[at_h].n = on - dn + sn;
            } else if (what == 7) { CHECK(undo() == (at_h > 0)); if (at_h) at_h--; }
            else if (what == 8) { CHECK(redo() == (at_h + 1 < nh)); if (at_h + 1 < nh) at_h++; }
            else gap_to(rnd(len() + 1));
            const char *m = hist[at_h].p;
            u32 n = hist[at_h].n, l = 0, ln = 1;
            CHECK(len() == n && !memcmp(span(0, n), m, n));
            CHECK(modified() == (at_h != 0));
            for (u32 k = 0; k < n; k++) ln += m[k] == '\n';
            CHECK(nlines() == ln);
            CHECK(lstart(0) == 0);
            for (u32 k = 0; k < n; k++) {
                CHECK(lineof(k) == l);
                if (m[k] == '\n') { CHECK(lend(l) == k); l++; CHECK(lstart(l) == k + 1); }
            }
            CHECK(lend(l) == n);
            for (u32 p = 0; p < n; ) { u32 q = nextc(p); CHECK(q > p); if (n < 400) CHECK(prevc(q) < q); p = q; }
            tw = 1 + rnd(20);
            wrap = rnd(4) > 0;
            u32 all = 0;
            // Every character is in one screen row and found there. Slow, so not after every edit.
            for (u32 k = 0; k < ln && n < 400 && i % 30 == 0; k++) {
                u32 a = lstart(k), e = lend(k), p = a, r = 0, in = 0;
                for (u32 q = a; q < e && (at(q) == ' ' || at(q) == '\t'); ) q = nextc(q), in = colat(k, q);
                if (in > (tw - 1) / 2) in = (tw - 1) / 2;
                for (struct vrow v; ; r++) {
                    v = row_at(k, r, UINT32_MAX);
                    u32 want_c = v.c0, want_e = wrap ? slow_rowend(span(a, e), e - a, v.a, &want_c, v.in) : e - a;
                    CHECK(v.e == want_e && (a + v.e == e || v.c1 == want_c));
                    CHECK(v.in == (r ? in : 0) && colat(k, a + v.a) == v.c0 + v.in);
                    CHECK(v.k == r && a + v.a == p && (v.e > v.a || a == e) && (wrap || a + v.e == e));
                    CHECK(!wrap || tw < 3 || a + v.e == e || v.c1 - v.c0 <= tw || at(a + v.e - 1) == '\t');
                    u32 ql = 0, qk = 0;
                    CHECK(move_rows(&ql, &qk, all + r) && ql == k && qk == r);
                    CHECK(apart(0, 0, k, r, UINT32_MAX - 9) == all + r);
                    CHECK(move_rows(&ql, &qk, -(long)(all + r)) && !ql && !qk);
                    for (; p < a + v.e; p = nextc(p)) {
                        CHECK(row_at(k, UINT32_MAX, p).k == r);
                        CHECK(offat(k, r, colat(k, p) - v.c0) == p);
                    }
                    if (p == e) break;
                }
                CHECK(row_at(k, UINT32_MAX, e).k == r);
                all += r + 1;
            }
            if (lang) {
                states(rnd(ln));
                int st = 0;
                static u8 col[1 << 20];
                for (u32 k = 0; k < ln; k++) {
                    u32 a = lstart(k), b = lend(k);
                    if (k <= hv) CHECK(*lst(k) == st);
                    int s1 = hl(span(a, b), b - a, st, NULL), s2 = hl(span(a, b), b - a, st, col);
                    if (s1 != s2) printf("line: %.*s\n", (int)(b - a), span(a, b));
                    CHECK(s1 == s2);
                    st = s1;
                }
            }
        }
        for (int k = 0; k < nh; k++) free(hist[k].p);
        free(buf); free(lo); free(ls);
        lo = NULL; ls = NULL; buf = NULL;
    }
    puts("model: ok");
    return 0;
}
