"""Drives the editor in a pty with a minimal terminal behind it. Usage: e2e.py BINARY [TEST...]
Most of the time is spent waiting for the screen, so many tests run at once. JOBS=1: one after another."""
import base64, fcntl, multiprocessing, os, pty, random, re, select, shutil, signal, struct, subprocess, sys, tempfile, termios, time, traceback, unicodedata

BIN = os.path.abspath(sys.argv[1])
NAME = os.path.basename(BIN).split('-')[0]
TABS = False                    # may raw tabs reach the terminal?
KITTY = False                   # does the terminal speak the kitty keyboard protocol?
LOCALE = 'C'                    # the editor must handle UTF-8 regardless
UP, DOWN, RIGHT, LEFT, HOME, END = '\x1b[A', '\x1b[B', '\x1b[C', '\x1b[D', '\x1b[H', '\x1b[F'
SR, SL, SD, SEND = '\x1b[1;2C', '\x1b[1;2D', '\x1b[1;2B', '\x1b[1;2F'
CR, CL, CHOME, CEND = '\x1b[1;5C', '\x1b[1;5D', '\x1b[1;5H', '\x1b[1;5F'
DEL, BTAB = '\x1b[3~', '\x1b[Z'
def ctrl(c): return chr(ord(c) & 31)
SAVE, QUIT, UNDO, REDO, COPY, CUT, PASTE, FIND, ALL = map(ctrl, 'sqzycxvfa')
BS, ESC = '\x7f', '\x1b'

def kitty(b):                   # the same keys as CSI u, each with its release
    def one(m):
        k = m[0].decode()
        if len(k) == 2 and k[1].islower(): return f'\x1b[{ord(k[1])};3u\x1b[{ord(k[1])};3:3u'        # Alt
        if k == '\x1b[Z': return '\x1b[9;2u\x1b[9;2:3u'
        if len(k) > 1: return k if '<' in k or '99;' in k or k[1] == 'O' else k + re.sub(r'\[(\d*)(;\d+)?([A-D~HF])$', lambda n: f'[{n[1] or 1}{n[2] or ";1"}:3{n[3]}', k)
        c, u = {'\r': '13', '\t': '9', '\x7f': '127', '\x1b': '27', '\x08': '127;5', '\0': '32;5'}.get(k), ord(k)
        if not c: c = f'{u + 96};5' if u < 32 else f'{ord(k.lower())}:{u};2;{u}' if k.isupper() else f'{u};;{u}' if u < 128 else f'0;;{u}'
        s = ('\x1b[57441;2u', '\x1b[57441;1:3u') if k.isupper() else ('', '')
        return s[0] + f'\x1b[{c}u' + '\x1b[' + c.split(';')[0] + (';5' if ';5' in c else ';1') + ':3u' + s[1]
    return b if b.startswith((b'\x1b[200~', b'\x1b]')) else ''.join(one(m) for m in re.finditer(rb'\x1b\[[0-9;<]*[A-Za-z~]|\x1bO.|\x1b[a-z]|[\0-\x7f]|[\xc0-\xff][\x80-\xbf]*', b)).encode()

def w(c):
    if unicodedata.category(c) in ('Mn', 'Me', 'Cf'): return 0
    return 2 if unicodedata.east_asian_width(c) in 'WF' else 1

class Term:
    # The row of the menu is one more than rows and not in scr, inv, att, y: they begin with the text. all: all rows
    def __init__(s, args, rows=12, cols=60, osc=True, env=None, cwd='.', paper=None):
        s.size(rows, cols); s.osc, s.clip, s.buf, s.paper, s.grounds = osc, '', b'', paper, set()      # paper: colour of the background
        s.blank(); s.sty = ''       # SGR 1, 3, 4 that are on
        s.ry = s.x = 0; s.rev = False; s.shown = True; s.alive = True; s.bytes = 0
        s.pid, s.fd = pty.fork()
        if s.pid == 0:
            time.sleep(.02); os.chdir(cwd)
            os.environ.update({'TERM': 'foot', 'LANG': LOCALE, 'ASAN_OPTIONS': 'detect_leaks=0:log_path=/tmp/cano-asan', **(env or {})})
            os.execv(BIN, [BIN] + args)
        fcntl.ioctl(s.fd, termios.TIOCSWINSZ, struct.pack('HHHH', s.rows, cols, 0, 0))
        s.wait(lambda: 'b' in s.att[-1][0], 20)       # the status line
    def size(s, rows, cols): s.rows, s.cols = rows + (rows >= 9 and cols >= 40), cols
    def blank(s): s.all = [[[e] * s.cols for _ in range(s.rows)] for e in (' ', False, '')]
    bar = property(lambda s: int(''.join(c or '' for c in s.all[0][0]).startswith(' File  Edit  ')))
    scr, inv, att = (property(lambda s, i=i: s.all[i][s.bar:]) for i in range(3))
    y = property(lambda s: s.ry - s.bar)
    def text(s): return [re.sub('[ \u2800-\u28ff]+$', '', ''.join(c for c in r if c is not None)) for r in s.scr]      # without the map
    def map(s): return [''.join(r[-10:]) for r in s.scr[:-1]], [i for i, a in enumerate(s.att[:-1]) if 'b' in a[-1]]    # and the rows that are marked in it
    def status(s): return s.text()[-1]
    def top(s): return ''.join(c or '' for c in s.all[0][0])     # the first row, the menu if there is one
    def pump(s, t=.05):
        got = False
        while s.alive and select.select([s.fd], [], [], t)[0]:
            try: d = os.read(s.fd, 1 << 16)
            except OSError: d = b''
            if not d: s.alive = False; break
            got = True; s.bytes += len(d); s.buf += d; s.feed()
        return got
    def feed(s):
        while s.buf:
            b = s.buf
            if b[0] == 27:
                if len(b) < 2: return
                if b[1:2] == b'[':
                    m = re.match(rb'\x1b\[([?<>]?)([0-9;]*)([@-~])', b)
                    if not m: assert len(b) < 40, b[:60]; return
                    s.buf = b[m.end():]; s.csi(m[1], m[2].decode(), m[3].decode()); continue
                if b[1:2] == b']':
                    e = b.find(b'\x1b\\', 2)
                    if e < 0: return
                    s.buf = b[e + 2:]; o = b[2:e]
                    if o == b'52;c;?':
                        if s.osc: s.send(b'\x1b]52;c;' + base64.b64encode(s.clip.encode()) + b'\x1b\\')
                    elif o == b'11;?' and s.paper: s.send(f'\x1b]11;rgb:{s.paper}'); time.sleep(.05); s.send('\x1b\\')
                    elif o.startswith(b'52;c;'): s.clip = base64.b64decode(o[5:]).decode('utf8', 'replace')
                    continue
                raise AssertionError(b[:20])
            n = 1 if b[0] < 0x80 else 2 if b[0] < 0xe0 else 3 if b[0] < 0xf0 else 4
            if len(b) < n: return
            c = b[:n].decode(); s.buf = b[n:]          # raises on invalid UTF-8 reaching the terminal
            if c == '\r': s.x = 0; continue
            if c == '\n': s.ry = min(s.ry + 1, s.rows - 1); continue
            if c == '\t' and TABS: s.x = min((s.x // 8 + 1) * 8, s.cols - 1); continue
            assert n > 1 or b[0] >= 32, ('control byte on screen', b[:20])
            k = w(c)
            if k == 0 or c in '🏻🏼🏽🏾🏿':
                if s.x: s.all[0][s.ry][s.x - 1] = (s.all[0][s.ry][s.x - 1] or '') + c
                continue
            if s.x + k > s.cols: s.x = s.cols - k
            for i in range(k): s.all[0][s.ry][s.x + i] = None if i else c; s.all[1][s.ry][s.x + i] = s.rev; s.all[2][s.ry][s.x + i] = s.sty
            s.x += k
    def csi(s, q, a, f):
        v = [int(x or 0) for x in a.split(';')]
        if q:
            if f in 'hl' and v[0] == 25: s.shown = f == 'h'
            if q == b'?' and f == 'u' and KITTY: os.write(s.fd, b'\x1b[?31u')
            return
        if f == 'H': s.ry, s.x = max(v[0], 1) - 1, (v[1] if len(v) > 1 else 1) - 1
        elif f == 'G': s.x = v[0] - 1
        elif f == 'X':
            for g, e in zip(s.all, (' ', False, re.sub('[^bc]', '', s.sty))): g[s.ry][s.x:s.x + v[0]] = [e] * len(g[s.ry][s.x:s.x + v[0]])
        elif f == 'J': s.blank()
        elif f == 'm':
            i = 0
            while i < len(v):
                if v[i] == 48: s.sty = re.sub('[bc]', '', s.sty) + 'cb'[v[i + 2] not in (235, 255)]      # c: the line of the cursor
                if v[i] == 48: s.grounds.add(v[i + 2])
                if v[i] in (38, 48): i += 3; continue
                if v[i] == 0: s.rev = False; s.sty = ''
                if v[i] in (1, 3, 4): s.sty += str(v[i])
                if v[i] == 7: s.rev = True
                if v[i] == 22: s.sty = s.sty.replace('1', '')
                if v[i] == 24: s.sty = s.sty.replace('4', '')
                i += 1
        elif f == 'r': s.region = (v[0] - 1, v[1] - 1) if a else (0, s.rows - 1); s.ry = s.x = 0
        elif f in 'LM':
            lo, hi = s.region; assert lo <= s.ry <= hi, s.ry
            for g, e in zip(s.all, (' ', False, '')):
                for _ in range(v[0]):
                    del g[s.ry if f == 'M' else hi]; g.insert(hi if f == 'M' else s.ry, [e] * s.cols)
        elif f == 't': pass
        else: raise AssertionError((q, a, f))
        assert 0 <= s.ry < s.rows and 0 <= s.x <= s.cols, (a, f)
    def settle(s):                  # silent and waiting for input, not for the disk or the CPU
        while s.pump(.12) or s.alive and open(f'/proc/{s.pid}/stat').read().rsplit(')')[1].split()[0] != 'S' or s.pump(.01): pass
    def send(s, b):
        if isinstance(b, str): b = b.encode()
        while b:
            select.select([], [s.fd], [], 5)
            n = os.write(s.fd, b[:2048]); b = b[n:]
            if b: s.pump(0)
    def keys(s, *ks):
        for k in ks:
            if s.bar: k = re.sub(r'(\x1b\[<\d+;\d+;)(\d+)', lambda m: m[1] + str(int(m[2]) + 1), k)
            s.send(kitty(k.encode()) if KITTY else k); s.pump(.06)
        return s
    def wait(s, cond, t=3):
        e = time.time() + t
        while time.time() < e:
            s.pump(.02)
            if cond(): return True
        return False
    def resize(s, rows, cols):
        s.size(rows, cols); s.blank(); s.ry, s.x = min(s.ry, s.rows - 1), min(s.x, cols - 1)
        fcntl.ioctl(s.fd, termios.TIOCSWINSZ, struct.pack('HHHH', s.rows, cols, 0, 0)); s.pump(.1)
    def code(s, t=5):
        e = time.time() + t
        while time.time() < e:
            s.pump(.02)
            p, st = os.waitpid(s.pid, os.WNOHANG)
            if p: os.close(s.fd); s.alive = False; return st
        os.kill(s.pid, 9); os.waitpid(s.pid, 0); os.close(s.fd)
        return 'hangs'
    def boxed(s):                   # the rows of the menu or the completion, the selected one is marked
        s.pump(.02); return [re.sub('  +', ' ', m[1].strip().replace('▌', '>')) for r in s.text()[:-1] if (m := re.search('│(.*)[│┃]', r))]
    def selected(s):
        return '\n'.join(''.join(c for c, i in zip(r, v) if i and c) for r, v in zip(s.scr[:-1], s.inv[:-1]) if any(v))

    def hits(s, sizes=False):       # what the list of ^P shows: its title, what was typed and the hits
        x = s.text(); m = re.match('[╭┌]─ (.*?) ─', x[0])
        if not m: return x[0].split(':')[0], x[0].split(': ', 1)[-1].split('  ')[0], [re.sub('  +', '  ', l[4:]) for l in x[1:] if l]
        end = next(i for i, l in enumerate(x[3:], 3) if l[0] in '├╰└'); size = r'  [\d.]+[kMG]B$' if m[1] == 'Go to' and not sizes else '$'
        return m[1], re.split('  +| │', x[1][4:])[0], [re.sub(size, '', re.sub('  +', '  ', l[1:-1].strip(' ▌')[2:])) for l in x[3:end] if l[1:-1].strip() and 'Nothing found' not in l]
    def searched(s): return s.wait(lambda: ' files' in ''.join(s.text()[:2]) and not re.search('[⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏]', ''.join(s.text()[:2])))
    def preview(s):                 # the title of the lower half and its rows
        x = s.text(); i = next(i for i, l in enumerate(x[3:], 3) if l[0] == '├')
        return [x[i][3:].split(' ─')[0]] + [l[1:-1].rstrip() for l in x[i + 1:-1]]

    def styled(s, k):               # pieces of text with this attribute
        return ''.join(c or '' if k in a else '\n' for r, v in zip(s.scr[:-1], s.att[:-1]) for c, a in [*zip(r, v), ('', '')]).split('\n')

D = F = ''                      # folder of the running test and a file in it, see run()
def put(b, p=None):
    with open(p or F, 'wb') as f: f.write(b if isinstance(b, bytes) else b.encode())
def get(p=None):
    with open(p or F, 'rb') as f: return f.read()
def eq(a, b, what=''):
    if a != b: raise AssertionError(f'{what}\n  got  {a!r:.600}\n  want {b!r:.600}')
def edit(src, *ks, want=None, f=None, end=(SAVE, QUIT), **kw):
    f = f or F; put(src, f); t = Term([f], **kw); t.keys(*ks, *end)
    eq(t.code(), 0, 'exit code'); 
    if want is not None: eq(get(f), want if isinstance(want, bytes) else want.encode(), 'file')
    return t

tests = []
def test(f): tests.append(f); return f

@test
def typing():
    edit('eins\nzwei\n', 'X', DOWN, END, '!', '\r', 'neu ä€😀', want='Xeins\nzwei!\nneu ä€😀\n')
@test
def alt_keys():
    for k in '\x1b_', '\x1bP', '\x1b^', '\x1b]', '\x1ba': edit('\n', k, 'a', '5', '2 b', want='a52 b\n')
    edit('\n', '\x1b]52;c;', 'YWJj', '\x1b\\', 'x', want='x\n')      # the clipboard, when nobody waits for it any more
@test
def deleting():
    edit('abc\ndef\n', DEL, END, DEL, BS, want='bdef\n')
    edit('a👍🏽b e\u0301x\n', RIGHT, RIGHT, BS, want='ab e\u0301x\n')
    edit('e\u0301x\n', RIGHT, BS, want='x\n')
    edit('👨‍👩‍👧x🇦🇹y\n', DEL, RIGHT, DEL, want='xy\n')
    edit('foo bar baz\n', END, '\x08', CHOME, '\x1b[3;5~', want='bar \n')
@test
def undo_redo():
    edit('a\n', *'foo', ' ', *'bar', UNDO, want='foo a\n')
    edit('a\n', *'foo', ' ', *'bar', UNDO, UNDO, REDO, want='foo a\n')
    edit('abc\n', END, BS, BS, UNDO, end=(QUIT,), want='abc\n')
    edit('abc\n', SR, SR, 'x', UNDO, 'y', want='abyc\n')
@test
def clipboard():
    edit('alpha äö\nbeta\n', SR, SR, SR, COPY, END, PASTE, want='alpha äöalp\nbeta\n')
    edit('a\nb\nc\n', DOWN, CUT, DOWN, PASTE, want='a\nc\nb\n')
    edit('a\nb\n', RIGHT, COPY, PASTE, want='a\na\nb\n')
    edit('abcdef\n', SR, SR, COPY, RIGHT, SR, SR, PASTE, want='ababef\n')
    put('x\n'); t = Term([F]); t.clip = 'von\r\naußen'; t.keys(PASTE, SAVE, QUIT); eq(t.code(), 0); eq(get(), 'von\naußenx\n'.encode())
    edit('ab\n', SR, COPY, PASTE, PASTE, want='aab\n', osc=False)
    put('x' * 300000 + '\n'); t = Term([F]); t.keys(ALL, COPY); t.wait(lambda: len(t.clip) == 300001); eq(len(t.clip), 300001)
    t.keys(CEND, PASTE); t.wait(lambda: '●' in t.status()); t.keys(SAVE, QUIT); eq(t.code(), 0); eq(len(get()), 600002)
@test
def bracketed_paste():
    edit('x\n', '\x1b[200~  a\r\tb\r\n  c\x1b[201~', want='  a\n\tb\n  cx\n')
    big = ''.join(f'zeile {i}\n' for i in range(200000))
    put(''); t = Term([F]); t0 = time.time(); t.send('\x1b[200~' + big + '\x1b[201~'); t.wait(lambda: '200001/' in t.status(), 20)
    t.keys(SAVE, QUIT); eq(t.code(), 0); eq(get(), big.encode())
@test
def indenting():
    edit('if x:\n    a\n', DOWN, END, '\r', 'b', want='if x:\n    a\n    b\n')
    edit('    a\n    b\n', '\t', want='        a\n    b\n')
    edit('a\nb\nc\n', SD, SD, '\t', BTAB, '\t', want='    a\n    b\nc\n')
    edit('\ta\n', END, '\r', '\t', 'b', want='\ta\n\t\tb\n')
    edit('x\n    ab', CEND, SL, SR, BTAB, BS, want='x\na')      # empty selection must not survive
    edit('    a\n', RIGHT, RIGHT, RIGHT, RIGHT, BS, want='a\n')
@test
def searching():
    edit('eins Haus\nzwei haus\nHÄUSER\n', FIND, *'haus', '\r', 'X', want='eins X\nzwei haus\nHÄUSER\n')
    edit('eins Haus\nzwei haus\nHÄUSER\n', FIND, *'haus', DOWN, '\r', 'X', want='eins Haus\nzwei X\nHÄUSER\n')
    edit('eins Haus\nzwei haus\nHÄUSER\n', FIND, *'Haus', '\r', FIND, '\r', 'X', want='eins X\nzwei haus\nHÄUSER\n')
    edit('eins Haus\nzwei haus\nHÄUSER\n', FIND, *'häus', '\r', 'X', want='eins Haus\nzwei haus\nXER\n')
    edit('a b a b a\n', FIND, 'a', FIND, FIND, UP, '\r', 'X', want='a b X b a\n')
    edit('a b A b a\n', FIND, 'a', '\r', FIND, '\r', FIND, '\r', 'X', want='a b A b X\n')     # ^F on a hit: the next one
    edit('a b a b a\n', FIND, 'a', '\r', FIND, 'b', '\r', 'X', want='a X a b a\n')
    edit('a b a b a\n', FIND, 'a', '\r', FIND, FIND, ESC, 'X', want='X b a b a\n')
    edit('ab ab ab\n', SR, SR, FIND, FIND, '\r', 'X', want='ab X ab\n')
    edit('ab ab ab\n', SR, SR, FIND, '\r', 'X', want='X ab ab\n')
    edit('b a a\n', FIND, 'a', '\r', CHOME, FIND, '\r', 'X', want='b X a\n')
    put('abc\nabd\n'); t = Term([F]); t.keys(FIND, 'zzz'); assert 'Not found' in t.status(), t.status()
    t.keys(ESC); t.keys('X', SAVE, QUIT); eq(t.code(), 0); eq(get(), b'Xabc\nabd\n')
@test
def line_prompt():
    put(''.join(f'{i}\n' for i in range(1, 501))); G = ctrl('g'); at = lambda: t.text()[t.y].split()
    def seen(n): assert [n, n] in [r.split() for r in t.text()], (n, t.text())
    t = Term([F], cols=80); t.keys(DOWN, DOWN, G); eq(t.status().split()[:6], ['Go', 'to', 'line:', '1', 'to', '501'])
    t.keys('7'); seen('7'); t.keys('x7'); eq(t.status().split()[:4], ['Go', 'to', 'line:', '77']); seen('77'); t.keys(BS); seen('7')
    t.keys(ESC); eq((at(), 'Line 3/501' in t.status()), (['3', '3'], True)); t.keys(G, '250', '\r'); eq((at(), 'Line 250/501' in t.status()), (['250', '250'], True))
    t.keys(G, '\r'); eq(at()[0], '250'); t.keys(G, '9' * 30, '\r'); assert 'Line 501/501' in t.status(), t.status(); t.keys(G, '0', '\r'); eq(at()[0], '1')
    t.keys(SR, G, '5', ESC); eq(t.selected(), '1'); t.keys(G, '5', '\r'); eq(t.selected(), ''); t.keys('X', '\x1bs', 'l', '1', '2', '\r', 'Y'); eq(at(), ['12', 'Y12'])
    t.keys(G, '\x1b[200~4\n5\x1b[201~', '\r', 'Z', SAVE, QUIT); eq(t.code(), 0); eq([l for l in get().decode().split('\n') if not l.isdigit()][:3], ['Z4', 'X5', 'Y12'])
@test
def start_line():
    many = ''.join(f'{i}\n' for i in range(1, 501))
    for arg in (['+77', F], [F + ':77']):
        put(many); t = Term(arg); t.keys('X', SAVE, QUIT); eq(t.code(), 0); assert b'\nX77\n' in get()
@test
def bytes_survive():
    raw = bytes(range(256)) * 3 + b'\xff\xfe\xc3'
    edit(raw, 'X', want=b'X' + raw)
    edit(b'a\r\nb\r\n', END, 'x', '\r', 'y', want=b'ax\r\ny\r\nb\r\n')
    edit(b'a\r\nb\n', 'x', want=b'xa\r\nb\n')
    edit('ohne', 'x', want='xohne')
    edit('\ufeffa\n', END, 'x', want='\ufeffax\n')
@test
def new_files():
    p = os.path.join(D, 'neu.txt')
    t = Term([p]); assert 'New file' in t.status(); t.keys('hallo', SAVE, QUIT); eq(t.code(), 0); eq(get(p), b'hallo\n')
    t = Term([]); t.keys('x', SAVE, *os.path.join(D, 'n2'), '\r', QUIT); eq(t.code(), 0); eq(get(os.path.join(D, 'n2')), b'x\n')
@test
def file_attributes():
    p, l = os.path.join(D, 'ziel'), os.path.join(D, 'link')
    put('a\n', p); os.chmod(p, 0o750); os.symlink('ziel', l)
    t = Term([l]); t.keys('x', SAVE, QUIT); eq(t.code(), 0)
    assert os.path.islink(l); eq(get(p), b'xa\n'); eq(os.stat(p).st_mode & 0o777, 0o750)
    h = os.path.join(D, 'hart'); os.link(p, h); t = Term([h]); t.keys('y', SAVE, QUIT); eq(t.code(), 0); eq(get(p), b'yxa\n')
    os.chmod(p, 0o440); t = Term([p]); assert 'Read-only' in t.status(); t.keys('z', SAVE)
    assert 'Not saved' in t.status(), t.status(); t.keys(QUIT, 'n'); eq(t.code(), 0); eq(get(p), b'yxa\n')
    left = [x for x in os.listdir(D) if x.startswith('.')]; eq(left, [], 'temp files')
@test
def outside_change():
    put('a\n'); t = Term([F]); t.keys('x'); put('anders\n'); t.keys(SAVE); assert 'another program' in t.status(), t.status()
    t.keys('n'); eq(get(), b'anders\n'); t.keys(SAVE, 'y'); t.wait(lambda: 'Saved' in t.status()); eq(get(), b'xa\n'); t.keys(QUIT); eq(t.code(), 0)
@test
def quitting():
    edit('a\n', 'x', end=(QUIT, 'n'), want='a\n')
    edit('a\n', 'x', end=(QUIT, 'y'), want='xa\n')
    edit('a\n', 'x', QUIT, ESC, 'y', end=(QUIT, 'y'), want='xya\n')
    edit('a\n', end=(ESC,), want='a\n')
    edit('a\n', 'x', ESC, ESC, 'y', end=(ESC, 'y'), want='xya\n')
    edit('ab\n', SR, ESC, 'x', end=(SAVE, ESC), want='axb\n')
@test
def mouse():
    m = lambda b, x, y, u='M': f'\x1b[<{b};{x};{y}{u}'
    edit('abc def\nghi\n', m(0, 7, 2), m(0, 7, 2, 'm'), 'X', want='abc def\nghXi\n')
    edit('abc def\nghi\n', m(0, 6, 1), m(32, 6, 2), m(0, 6, 2, 'm'), BS, want='ahi\n')
    edit('abc def\nghi\n', m(0, 10, 1), m(0, 10, 1, 'm'), m(0, 10, 1), m(0, 10, 1, 'm'), 'X', want='abc X\nghi\n')
    put(''.join(f'{i}\n' for i in range(1, 101))); t = Term([F]); t.keys(m(65, 5, 5), m(65, 5, 5)); eq(t.text()[0].split(), ['7', '7'])
    assert not t.shown; t.keys(m(64, 5, 5), m(64, 5, 5)); assert t.shown; t.keys(QUIT); eq(t.code(), 0)
@test
def markdown():
    p = os.path.join(D, 'a.md')
    put('# Top *i1*\n**b1** *i2* _i3_ ***bi*** a_b_c `*c*` 2 * 3 * \\*x*\n**b2 *bi2* b3** *i4 **bi3***\n- *i5\n'
        '[l1](x.md) https://a.b/c_d_e. (http://a.b/f_(g)) [![l2](i.png)](k) [no] (x)\n```\n*c* [c](c)\n```\n', p)
    t = Term([p], cols=100); got = lambda k: [x for x in t.styled(k) if x.strip(' 1')]      # not the number of the line
    eq(got('1'), ['**b1**', '***bi***', '**b2 *bi2* b3**', '**bi3**'])
    eq(got('3'), ['*i1*', '*i2*', '_i3_', '***bi***', '*bi2*', '*i4 **bi3***'])
    eq(got('4'), ['l1', 'x.md', 'https://a.b/c_d_e', 'http://a.b/f_(g)', '![l2](i.png)', 'k'])
    t.keys(QUIT); eq(t.code(), 0)
@test
def links():
    os.makedirs(os.path.join(D, 'bin'), exist_ok=True); os.makedirs(os.path.join(D, 'sub'), exist_ok=True)
    x, log, a = os.path.join(D, 'bin/xdg-open'), os.path.join(D, 'opened'), os.path.join(D, 'a.md')
    put(f'#!/bin/sh\necho "$1" >> {log}\n', x); os.chmod(x, 0o755); put('')
    put('[w](https://a.b/?q=1&r=2 "title") [h](#über-uns--more) [s](sub/b%20c.md#two) [i](p.png) [n](nix.md) [j](javascript:x) end\n' + 'x\n' * 40 + '## 🚀Über *uns* – more! ##\n', a)
    put('# One\n[back](../a.md)\n' + 'y\n' * 40 + '# Two\n', os.path.join(D, 'sub/b c.md')); put(b'\x89PNG\0', os.path.join(D, 'p.png'))
    def opened(): time.sleep(.2); r = get(log).decode().split('\n')[:-1]; put('', log); return r
    put('', log); t = Term([a], rows=10, cols=160, env={'PATH': os.path.join(D, 'bin') + ':/usr/bin:/bin'})
    at = lambda s: t.text()[0].index(s) + 1
    click = lambda x, b=16: t.keys(f'\x1b[<{b};{x};1M', f'\x1b[<{b};{x};1m')
    assert '^O Open' in t.top(), t.top(); keys = t.top().index('^S'); t.keys(ctrl('o')); eq(opened(), ['https://a.b/?q=1&r=2'])
    click(at('https') + 3); eq(opened(), ['https://a.b/?q=1&r=2']); click(at('[i]') + 1); eq(opened(), [os.path.join(D, 'p.png')])
    click(at('https') + 3, 0); click(at(' end') + 2); eq(opened(), []); assert '^O' not in t.top(), t.top(); eq(t.top().index('^S'), keys)      # the others stay
    click(at('[n]')); assert 'No such file' in t.status(), t.status(); click(at('[j]')); assert 'Not opened' in t.status(), t.status()
    t.keys(CHOME, 'X'); click(at('[s]')); t.wait(lambda: 'b c.md' in t.status()); eq(t.text()[0].split(), ['43', '#', 'Two']); assert t.shown
    t.keys(CHOME, DOWN, ctrl('o')); t.wait(lambda: 'a.md ' in t.status()); assert t.text()[0].startswith('  1 [w]'), t.text()[0]     # as on disk
    t.keys(QUIT); t.wait(lambda: 'b c.md' in t.status()); t.keys(QUIT); t.wait(lambda: 'b c.md' not in t.status())
    assert t.text()[0].startswith('  1 X[w]') and '●' in t.status(), t.text(); click(at('[h]')); eq(t.text()[0].split()[:3], ['42', '##', '🚀Über'])
    t.keys(ctrl('o')); assert 'No link' in t.status(), t.status(); t.keys(SAVE, QUIT); eq(t.code(), 0); assert get(a).startswith(b'X[w]'); eq(opened(), [])
    t = Term(['+#two', os.path.join(D, 'sub/b c.md')]); t.keys('Z', SAVE, QUIT); eq(t.code(), 0); assert b'\nZ# Two' in get(os.path.join(D, 'sub/b c.md'))
    t = Term([a], env={'PATH': '/nowhere'}); t.keys(RIGHT, RIGHT, ctrl('o')); assert 'xdg-open: ' in t.status(), t.status(); t.keys(QUIT); eq(t.code(), 0)
@test
def go_to():
    d = os.path.join(D, 'go'); os.makedirs(d + '/src/deep'); os.makedirs(d + '/node_modules'); P = ctrl('p')
    put('int top;\nstatic u32 draw_line(u32 l) {\n    u32 width = 3;\n    struct stat st;\n    draw_line(width);\n}\n#define ROWS 5\n', d + '/src/screen.c')
    put('import os\nclass Painter:\n    def draw_lines(self):\n        color = "red"\n        return f(color=color)\n', d + '/src/deep/paint.py')
    put('# Read me\nHow to draw lines with the Painter.\n', d + '/README.md'); put(b'draw_line\0', d + '/x.bin')
    put('ignored.txt\n', d + '/.gitignore'); put('draw_line here\n', d + '/ignored.txt'); put('draw_line\n', d + '/node_modules/m.js')
    def find(q, **kw):
        t = Term(['README.md'], cwd=d, cols=100, **{'rows': 40, **kw}); t.keys(P, q); t.searched(); return t, t.hits()[2]
    def close(t): t.keys(ESC); assert t.text()[0].startswith('  1 # Read'), t.text(); t.keys(ESC); eq(t.code(), 0)
    for git in False, True:
        if git: subprocess.run(['git', 'init', '-q', d], check=True)
        t, r = find('scr'); eq(r[0], 'screen.c  src/'); close(t)
        t, r = find('drwln'); eq(r[:2], ['static u32 draw_line(u32 l) {  src/screen.c:2', 'def draw_lines(self):  src/deep/paint.py:3']); close(t)
        t, r = find('draw_line'); eq(any('ignored' in x for x in r), not git, r); eq([x for x in r if 'node_mod' in x and not git], []); assert 'draw_line(width);  src/screen.c:5' in r, r; close(t)
        t, r = find('lines painter'); eq(r, ['How to draw lines with the Painter.  README.md:2']); close(t)
        t, r = find('screen width'); eq(r[0], 'u32 width = 3;  src/screen.c:3'); close(t)
        for q, w in ('Painter', 'class Painter:  src/deep/paint.py:2'), ('ROWS', '#define ROWS 5  src/screen.c:7'), ('top', 'int top;  src/screen.c:1'), ('color', 'color = "red"  src/deep/paint.py:4'):
            t, r = find(q); eq(r[0], w); eq(sum(x == w for x in r), 1); close(t)
        t, r = find('zzz'); eq(r, []); t.keys('\r'); eq(t.hits()[:2], ('Go to', 'zzz')); close(t)
    t, r = find('drwln'); eq(t.preview()[:4], ['src/screen.c', '  1  int top;', '  2  static u32 draw_line(u32 l) {', '  3      u32 width = 3;']); eq(t.selected(), 'draw_line')
    eq([len(l) for l in t.text()], [100] * 41); eq(t.shown and (t.y, t.x), (1, 9)); eq([i for i, l in enumerate(t.text()) if '▌' in l], [3])
    t.keys(DOWN); eq([i for i, l in enumerate(t.text()) if '▌' in l], [4]); eq(t.preview()[:3], ['src/deep/paint.py', '  1  import os', '  2  class Painter:']); eq(t.selected(), 'draw_lines')
    t.keys(DEL, BS * 5, 'x.bin'); eq(t.preview()[:2], ['x.bin', '']); t.keys(BS * 5, 'zzz'); eq(t.hits(), ('Go to', 'zzz', [])); assert 'Nothing found' in t.text()[3]; t.keys(ESC); assert t.text()[0].startswith('  1 # Read'), t.text(); t.keys(ESC); eq(t.code(), 0)
    put('```\n' + '*a*\n' * 30 + '*b* needle\n```\n*c* zebra\n' + 'x' * 300 + ' far\n', d + '/m.md')
    t, r = find('needle'); assert '*b* needle' in '\n'.join(t.preview()); eq([x for x in t.styled('3') if x], ['*b*', '*c*'])      # below *b* is still inside the code block
    t.keys(BS * 6, 'zebra'); eq([x for x in t.styled('3') if x], ['*c*', '*c*']); t.keys(BS * 5, ' far'); assert any(x.endswith(' far') for x in t.preview()), t.preview(); t.keys(ESC, ESC); eq(t.code(), 0); os.remove(d + '/m.md')
    t, r = find('drwln'); t.keys(DOWN); eq(t.selected(), 'draw_lines')
    t.keys('\r'); t.wait(lambda: 'paint.py' in t.status()); assert 'Line 3/' in t.status(), t.status()
    t.keys(P, 'paint'); t.keys(P); t.keys(P, 'readme\r'); t.wait(lambda: 'README.md' in t.status()); t.keys(ESC); t.wait(lambda: 'paint.py' in t.status()); t.keys(ESC); t.wait(lambda: 'README.md' in t.status())
    t.keys('new words\r', P, 'words'); t.searched(); eq(t.hits()[2][0], 'new words  README.md:1')      # unsaved text
    t.keys(BS * 5 + 'how\r'); assert 'Line 3/' in t.status(), t.status(); t.keys(ESC, 'n'); eq(t.code(), 0)
    t = Term([], cwd=d); t.keys(P, 'screen\r'); t.wait(lambda: 'screen.c' in t.status()); t.keys(ESC); eq(t.code(), 0)     # nothing to come back to
    t, r = find('draw', rows=6); t.keys(DOWN * 9, '\x1b[5~', '\x1b[<64;5;1M', '\x1b[<0;5;5M', '\x1b[<0;5;5m'); eq(t.hits()[0], 'Go to'); t.keys('\x1b[<0;5;5M', '\x1b[<0;5;5m'); t.wait(lambda: 'Line' in t.status()); assert 'Go to' not in t.status() or '^P' in t.status(); t.keys(ESC, ESC, ESC); eq(t.code(), 0)
    d += '/sizes'; os.makedirs(d); want = {}
    for i, (n, w) in enumerate([(0, '0kB'), (1, '1kB'), (1000, '1kB'), (1001, '2kB'), (999000, '999kB'), (999001, '1MB'), (1000001, '1.1MB'), (3050000, '3.1MB'), (12 * 10**6, '12MB'), (5 * 10**9, '5GB')]):
        put('', d + f'/f{i}'); os.truncate(d + f'/f{i}', n); want[f'f{i}'] = w
    os.symlink('nowhere', d + '/gone'); put('needle\n', d + '/t.txt')
    for c in 42, 100:
        t = Term([], cwd=d, cols=c, rows=40); t.keys(P, 'f'); t.searched(); eq(dict(x.split('  ') for x in t.hits(True)[2]), want); eq([len(l) for l in t.text()], [c] * 41)
        t.keys(BS, 'needle'); t.searched(); eq(t.hits(True)[2], ['needle  t.txt:1  1kB']); t.keys(BS * 6, 'gone'); t.searched(); eq(t.hits(True)[2], ['gone']); t.keys(ESC, ESC); eq(t.code(), 0)
    t = Term([], cwd=d, cols=41, rows=40); t.keys(P, 'needle'); t.searched(); eq(t.hits(True)[2], ['needle  t.txt:1']); t.keys(ESC, ESC); eq(t.code(), 0)     # no room
@test
def definition():
    d = os.path.join(D, 'def'); os.makedirs(d + '/sub'); O, F12 = ctrl('o'), '\x1b[24~'
    put('''#include "b.h"
struct p { int x, y; };
struct q { int y; };
enum { RED, BLUE = 4 };
static int count(int n) {
    int i = 1, k = 2;
    return n + i + k;
}
static int twice(int n, struct q *r) {
    int k = count(n) + BLUE;
    for (int i = 0; i < n; i++) k += i;
    return k + r->y + there(n) + both() + nowhere;
}
''', d + '/a.c')
    put('// there(1) is explained here\nint there(int n) {\n    int nowhere_else = n;\n    return n;\n}\nint both(void) {\n    return 1;\n}\n', d + '/b.c')
    put('int both(void) {\n    return 2;\n}\n', d + '/sub/c.c'); put('def there(): pass\ndef both(): pass\n', d + '/x.py'); put('there\n', d + '/t.txt')
    line = lambda n: t.keys(CHOME, DOWN * (n - 1), HOME)
    def at(word, k=O):         # goes to the definition of the first one in the line of the cursor
        s = t.text()[t.y]; t.keys(RIGHT * (s.index(word) - t.x), k); return t.y + 1, t.x - 4
    t = Term(['a.c'], cwd=d, rows=20, cols=130); assert '^O' in t.top(), t.top()
    line(12); eq(at('k'), (10, 8)); assert 'Esc leads back' in t.status(), t.status(); t.keys(ESC); eq((t.y, t.x), (11, 15))
    line(12); eq(at('r->'), (9, 34)); t.keys(ESC); line(12); eq(at('y +'), (3, 15)); t.keys(ESC); line(11); eq(at('n;'), (9, 21)); t.keys(ESC); line(7); eq(at('k'), (6, 15))
    line(10); eq(at('count', F12), (5, 11)); line(10); eq(at('BLUE'), (4, 12)); t.keys(O); t.searched(); eq(t.hits()[:2], ('Usages', 'BLUE')); t.keys(ESC)
    t.keys(ESC); eq((t.y, t.x), (9, 27)); t.keys(ESC); eq(t.y, 9); t.keys(ESC); eq(t.y, 6)            # one after the other
    line(12); at('return'); assert 'No name here' in t.status(), t.status(); at('nowhere'); t.wait(lambda: 'No def' in t.status()); assert 'No definition of nowhere found' in t.status(), t.status()
    line(12); at('there'); t.wait(lambda: 'b.c' in t.status()); assert 'Line 2/' in t.status(), t.status(); t.keys(ESC); t.wait(lambda: 'a.c' in t.status()); eq(t.y, 11)
    line(12); at('both'); t.wait(lambda: t.hits()[0] == 'Definition'); eq(t.hits()[:2], ('Definition', 'both')); eq([l.split('  ')[-1] for l in t.hits()[2]], ['b.c:6', 'sub/c.c:1'])
    t.keys(DOWN, '\r'); t.wait(lambda: 'c.c' in t.status() and 'Line' in t.status()); assert 'Line 1/' in t.status(), t.status(); t.keys(ESC); t.wait(lambda: 'a.c' in t.status())
    t.keys(O, 'expl'); t.wait(lambda: t.hits()[:2] == ('Go to', 'expl')); eq(t.hits()[:2], ('Go to', 'expl')); t.searched(); assert 'b.c:1' in t.hits()[2][0], t.hits(); t.keys(ESC); eq(t.y, 11)
    t.keys('\x1b[<16;17;10M', '\x1b[<16;17;10m'); eq((t.y, t.x), (4, 15)); t.keys(CHOME, '\r', ESC); eq((t.y, t.x), (10, 16)); t.keys(ESC, 'n'); eq(t.code(), 0)    # the place moves with the text
    put('import x\nLIMIT = 3\ndef run(self, there):\n    if there:\n        val = 1\n    else:\n        val = 2\n    return val + LIMIT + there + x.both()\ndef val(): pass\n', d + '/m.py')
    t = Term(['m.py'], cwd=d, rows=20, cols=130)
    for w, p in ('val', (5, 8)), ('LIMIT', (2, 0)), ('there', (3, 14)): line(8); eq(at(w), p); t.keys(ESC)
    line(8); at('both'); t.wait(lambda: 'x.py' in t.status()); assert 'Line 2/' in t.status(), t.status(); t.keys(ESC); t.wait(lambda: 'm.py' in t.status()); t.keys(ESC); eq(t.code(), 0)
    t = Term(['t.txt'], cwd=d, cols=130); assert '^O' not in t.top(), t.top(); t.keys(O); assert 'No link here' in t.status(), t.status(); t.keys(QUIT); eq(t.code(), 0)
@test
def usages():
    d = os.path.join(D, 'use'); os.makedirs(d + '/sub'); U, F12 = ctrl('u'), '\x1b[24;2~'
    put('static int total;\nstruct a { int size; };\nstruct b { int size; };\nstatic void add(int n) {\n    total += n;        // total\n}\nint main(void) {\n    int n = 3;\n    struct a x;\n    struct b y;\n'
        '    add(n + n);\n    total = 0; puts("total");\n    x.size = y.size;\n    y.size = n;\n    { int total = 1; add(total); }\n    shared();\n}\n', d + '/a.c')
    put('void shared(void) {\n}\n/* shared()\n   shared() */\nint other(void) {\n    shared(); int n; return p->size;\n}\n', d + '/sub/b.c'); put('shared()\n', d + '/c.py')
    put('import mod\ndef run(val):\n    val = 1\n    return val\ndef val(): pass\nclass P:\n    def go(self): self.go()\nval()\n', d + '/m.py')
    def uses(line, word, k=U):      # the lines in the list for the first one of these in that line
        t.keys(CHOME, DOWN * (line - 1), HOME); t.keys(RIGHT * (t.text()[t.y].index(word) - t.x), k); t.searched(); a, q, h = t.hits(); eq(a, 'Usages')
        return [int(x.split(':')[-1]) if x.split('  ')[-1].startswith(name + ':') else x.split('  ')[-1] for x in h]
    name = 'a.c'; t = Term(['a.c'], cwd=d, rows=40, cols=130); assert '^U' in t.top(), t.top()
    for l, w, want in (1, 'total', [1, 5, 12]), (5, 'n;', [4, 5]), (8, 'n ', [8, 11, 14]), (11, 'n ', [8, 11, 14]), (13, 'size', [2, 13, 'sub/b.c:6']), (14, 'size', [3, 13, 14, 'sub/b.c:6']), (3, 'size', [3, 13, 14, 'sub/b.c:6']), (15, 'total', [15]), (16, 'shared', ['sub/b.c:1', 16, 'sub/b.c:6']):
        eq(uses(l, w), want, f'{l} {w}'); t.keys(ESC)
    eq(uses(1, 'total', F12), [1, 5, 12]); t.keys(DOWN, '\r'); eq((t.y, t.x), (4, 8)); assert 'Esc leads back' in t.status(), t.status(); t.keys(ESC); eq((t.y, t.x), (0, 15)); t.keys(ESC); eq(t.code(), 0)
    name = 'm.py'; t = Term([d + '/m.py'], cwd=d, rows=40, cols=130)
    for l, w, want in (4, 'val', [2, 3, 4]), (5, 'val', [5, 8]), (7, 'go', [7]): eq(uses(l, w), want, f'{l} {w}'); t.keys(ESC)
    t.keys(ESC); eq(t.code(), 0)
    put('def f(): pass\nf()\n', D + '/out.py'); t = Term([D + '/out.py'], cwd=d + '/sub', cols=130, rows=30); t.keys(RIGHT * 4, U); t.searched(); eq(len(t.hits()[2]), 2); t.keys(ESC, ESC); eq(t.code(), 0)     # not below the folder
@test
def menu():
    put('one two\nthree\n' + 'x\n' * 30); F10, m = '\x1b[21~', lambda b, x, y, u='M': f'\x1b[<{b};{x};{y}{u}'      # y = 0: the titles
    top = lambda: t.top().split(' ^')[0].split()       # without the keys
    opened = lambda: t.boxed()
    t = Term([F], cols=80); eq(top(), ['File', 'Edit', 'Search', 'View']); eq(opened(), []); eq((t.text()[0], t.y), ('  1 one two', 0))
    t.keys(F10); eq(opened(), ['> Save ^S', 'Quit ^Q']); assert not t.shown; t.keys(DOWN); eq(opened(), ['Save ^S', '> Quit ^Q']); t.keys(DOWN); eq(opened(), ['> Save ^S', 'Quit ^Q']); t.keys(UP); eq(opened()[1], '> Quit ^Q')
    t.keys(RIGHT); eq(opened(), ['> Undo ^Z', 'Redo ^Y', 'Cut ^X', 'Copy ^C', 'Paste ^V', 'Select all ^A']); t.keys(LEFT, LEFT); eq(opened(), ['>✓ Wrap long lines ^W'])
    t.keys(ESC); eq(opened(), []); assert t.shown; eq(t.text()[:3], ['  1 one two', '  2 three', '  3 x']); t.keys(F10, F10); eq(opened(), [])
    t.keys('\x1be'); eq(opened()[0], '> Undo ^Z'); t.keys('\x1bs'); eq(opened(), ['> Find ^F', 'Go to line ^G', 'Go to everything ^P']); t.keys('zq', '\x1be', 'a'); eq(opened(), []); eq(t.selected().split()[:3], ['one', 'two', 'three'])
    t.keys(CHOME, 'Z', '\x1be', '\r'); eq(t.text()[0], '  1 one two'); t.keys('\x1be', DOWN, '\r'); eq(t.text()[0], '  1 Zone two'); t.keys(F10, UNDO); eq((opened(), t.text()[0]), ([], '  1 one two'))        # another key is not lost
    t.keys(m(0, 9, 0)); eq(opened()[0], '> Undo ^Z'); t.keys(m(0, 9, 0, 'm')); eq(len(opened()), 6); t.keys(m(0, 9, 0), m(0, 9, 0, 'm')); eq(opened(), [])       # the second click closes it
    t.keys(m(0, 3, 0), m(32, 9, 0), m(32, 12, 7)); eq(opened()[5], '> Select all ^A'); t.keys(m(0, 12, 7, 'm')); eq(opened(), []); assert 'three' in t.selected()     # held down
    t.keys(m(0, 9, 5), m(0, 9, 5, 'm')); y = t.y; t.keys(m(0, 3, 0), m(0, 3, 0, 'm'), m(0, 60, 8), m(0, 60, 8, 'm')); eq((opened(), t.y), ([], y)); t.keys(m(0, 50, 0), m(0, 50, 0, 'm')); eq((opened(), t.y), ([], y))
    t.keys('\x1bv', '\r'); assert 'not wrapped' in t.status(), t.status(); t.keys('\x1bv'); eq(opened(), ['> Wrap long lines ^W']); t.keys(ESC)
    t.resize(6, 80); eq(top()[:3], ['1', 'one', 'two']); t.keys(F10); eq(opened(), []); t.resize(12, 39); eq(top()[:2], ['1', 'one']); t.resize(12, 40); eq(top(), ['File', 'Edit', 'Search', 'View']); t.keys('\x1bv'); eq(opened(), ['> Wrap long lines ^W'])
    t.keys(ESC, '\x1bf', 'q'); eq(t.code(), 0)
    put('int a;\nint b = a;\n', F + '.c'); t = Term([F + '.c'], cols=80); eq(top(), ['File', 'Edit', 'Search', 'Code', 'View']); t.keys(DOWN, END, LEFT, '\x1bc'); eq(opened(), ['> Definition ^O', 'Usages ^U', 'Complete ^␣']); t.keys('d'); eq((t.y, t.x), (0, 8)); t.keys(ESC, ESC); eq(t.code(), 0)
    put('# a\n[b](#a)\n', F + '.md'); t = Term([F + '.md'], cols=80); t.keys(DOWN, RIGHT, '\x1bs', 'o'); eq(t.y, 0); t.keys(ESC); eq(t.code(), 0)
@test
def light():                        # greys that fit the background of the terminal
    put('a\n')
    for paper, line in (None, 235), ('0000/0000/0000', 235), ('1e/1e/2e', 235), ('ffff/ffff/ffff', 255), ('fd/f6/e3', 255), ('0000/ffff/0000', 255), ('x', 235):
        t = Term([F], paper=paper); t.pump(.2); t.grounds.clear(); t.keys('b'); assert line in t.grounds and 490 - line not in t.grounds, (paper, t.grounds); eq(t.text()[0], '  1 ba'); t.keys(QUIT, 'n'); eq(t.code(), 0)
@test
def brackets():
    f = F + '.c'; put('int f(int a[3]) {\n    g((1), ")", a[(2)]);   // (x)\n    if (a) {\n        b(\n    }\n}\n', f)
    t = Term([f], rows=12, cols=60); marked = lambda: [(y, x - 4) for y, a in enumerate(t.att[:-1]) for x, s in enumerate(a[:-11]) if 'b' in s]
    go = lambda y, x: t.keys(CHOME, DOWN * y, HOME, *[RIGHT] * (x - (4 * (y in (1, 2, 4)) + 8 * (y == 3))))
    for y, x, want in (0, 5, [(0, 5), (0, 14)]), (0, 15, [(0, 5), (0, 14)]), (0, 11, [(0, 11), (0, 13)]), (0, 16, [(0, 16), (5, 0)]), (1, 5, [(1, 5), (1, 22)]), (1, 6, [(1, 6), (1, 8)]), (1, 12, []), (1, 30, [(1, 30), (1, 32)]), (3, 9, []), (0, 1, []):
        go(y, x); eq(marked(), want, f'{y} {x}')
    t.keys(CEND, UP); eq(marked(), [(0, 16), (5, 0)]); t.resize(5, 60); t.keys(CEND, UP); eq(marked(), []); t.keys(ESC); eq(t.code(), 0)
    put('(a)\n'); t = Term([F]); eq(marked(), []); t.keys(ESC); eq(t.code(), 0)
@test
def completion():
    d = os.path.join(D, 'comp'); os.makedirs(d); S = '\0'
    put('#include "b.h"\nstruct p { int xpos, ypos; struct q *next; };\n\nint main(void) {\n    struct p one, *two;\n    \n}\n', d + '/a.c')
    put('struct q {\n    int width;     // of it\n    char *name;\n};\ntypedef struct {\n    int deep;\n} pit;\nint how_wide(struct q *x) {\n    return x->width;\n}\n', d + '/b.c')
    put('import mod\nclass Pen:\n    ink = 3\n    def __init__(self):\n        self.color = 1\n    def draw(self, x):\n        pass\npen = Pen()\n', d + '/a.py'); put('def helper(): pass\nLIMIT = 3\n', d + '/mod.py')
    def lists(*want): t.wait(lambda: t.boxed() == list(want)); eq(t.boxed(), list(want))
    row = lambda: t.text()[t.y][4:].strip()
    t = Term(['+6', 'a.c'], cwd=d, rows=20, cols=130); assert '^␣' in t.top(), t.top()
    t.keys(END, 'one.'); lists('>xpos', 'ypos', 'next'); t.keys(DOWN); lists('xpos', '>ypos', 'next'); t.keys(UP, UP); lists('xpos', 'ypos', '>next'); t.keys('\t'); lists(); eq(row(), 'one.next')
    t.keys('->'); lists('>width', 'name'); t.keys('n'); lists('>name'); t.keys(BS); lists('>width', 'name'); t.keys(ESC); lists(); eq(row(), 'one.next->')        # from another file
    t.keys('wid', '\r'); eq(row(), ''); t.keys('two->', 'y'); lists('>ypos'); t.keys('\r', ' = 1;'); eq(row(), 'two->ypos = 1;')      # a name that was typed without the list
    t.keys('\r', 'one.', '\r'); eq(row(), ''); t.keys('one.xpos = 2;'); eq(row(), 'one.xpos = 2;'); lists()
    t.keys('\r', 'one.', 'xpos', '\r'); eq(row(), ''); t.keys('how', S); lists('>how_wide', 'throw'); t.keys(f'\x1b[<0;10;{t.y + 3}M', f'\x1b[<0;10;{t.y + 3}m'); eq(row(), 'how_wide')
    t.keys(BS * 8, 'hwd', S); lists('>how_wide'); t.keys('\r', '(one.', 'yp', '\t', ');'); eq(row(), 'how_wide(one.ypos);'); t.keys(UNDO, UNDO); eq(row(), 'how_wide(one.yp')
    t.keys('\r', '// one.'); lists(); t.keys('\r', 'puts("one.'); lists(); t.keys('");', '\r', 'zzz', S); t.wait(lambda: 'Nothing to complete' in t.status()); assert 'Nothing to complete' in t.status(), t.status()
    t.keys(CEND, 'pit p;', '\r', 'p.'); lists('>deep'); t.keys(SAVE); lists(); t.resize(10, 130); t.keys(*'\r' * 7, 'p.'); lists('>deep'); eq((t.y, t.text()[6][4:].strip(' ▌│')), (8, 'deep'))      # above the cursor
    t.keys(ESC, SAVE, ESC); eq(t.code(), 0)
    t = Term(['a.py'], cwd=d, rows=20, cols=130); t.keys(CEND, 'pen.'); lists('>ink', 'color', 'draw'); t.keys('dr\t', '\r', 'Pen.', 'i', '\t'); eq(row(), 'Pen.ink'); t.keys('\r', 'mod.'); lists('>helper', 'LIMIT')
    t.keys(ESC, CHOME, DOWN * 6, END, '\r', 'self.', 'c'); lists('>color'); t.keys(ESC, QUIT, 'n'); eq(t.code(), 0)
    for f in 'a.md', 'a.txt', 'a.json':
        put('word wording\n', d + '/' + f); t = Term([f], cwd=d, cols=130); assert '^␣' not in t.top(), t.top(); t.keys('wo', S); lists(); t.keys(BS, 'x.'); lists(); t.keys(QUIT, 'n'); eq(t.code(), 0)
@test
def kitty_keys(f=None):         # the tests of the keys once more, then what is new
    global KITTY
    KITTY = True
    try:
        if f: f(); return
        put('x\n'); t = Term([F], cwd=D, cols=140); t.wait(lambda: '⇧⇧ Go to' in t.top()); assert '⇧⇧ Go to' in t.top(), t.top()
        down, up = '\x1b[57441;2u', '\x1b[57441;1:3u'
        t.send(down + up); t.pump(.7); t.send(down + up); t.pump(.1); assert '─ Go to' not in t.text()[0]      # too slow
        t.pump(.6); t.send(down + kitty(b'A').decode() + up + down + up); t.pump(.1); assert '─ Go to' not in t.text()[0]
        t.send(down + '\x1b[1;2C\x1b[1;2:3C' + up + down + '\x1b[1;2C' + up); t.pump(.1); assert '─ Go to' not in t.text()[0]
        t.pump(.6); t.send(down + '\x1b[57441;2:2u' + up + down); t.pump(.1); assert '─ Go to' not in t.text()[0]
        t.send(up); t.pump(.1); assert '─ Go to' in t.text()[0], t.text()[0]; t.send(down + up + down + up); t.pump(.1); assert '─ Go to' not in t.text()[0]
        t.keys(UNDO); eq(t.text()[0], '  1 x'); n = t.bytes; t.send('\x1b[97;1:3u' * 5); t.pump(.1); eq(t.bytes, n)       # releases draw nothing
        t.send('\x1b[1079::122;5u\x1b[57420u'); t.pump(.1); assert 'Line 2/' in t.status(), t.status(); t.keys(QUIT); eq(t.code(), 0)
    finally: KITTY = False
kitty_keys.args = [None, typing, deleting, undo_redo, clipboard, indenting, searching, quitting, mouse, links, definition, usages, completion, menu, line_prompt]
@test
def display():
    put('\ta\x01\xe4b\n'.encode('latin1') + 'wide 漢字 x\n'.encode() + b'0123456789' * 20 + b'\n'); t = Term([F], cols=51); t.keys(ctrl('w'))
    s = t.text(); eq(s[0], '  1     a^A\ufffdb'); eq(s[1], '  2 wide 漢字 x'); eq(len(s[2]), 40)
    t.keys(DOWN, DOWN, END); assert t.text()[2].endswith('9'), t.text()[2]; eq((t.y, t.scr[2][t.x - 1]), (2, '9'))
    t.keys(CHOME, SD); eq(t.selected(), '    a^A\ufffdb '); t.keys(QUIT); eq(t.code(), 0)
    for up in (ctrl('w'), UP, UP), (CHOME,):
        t = Term([F], rows=2, cols=8); t.keys(DOWN, DOWN, END, 'x', *up); t.resize(2, 1); t.resize(30, 200); assert 'wide' in t.text()[1]; t.keys(QUIT, 'n'); eq(t.code(), 0)
@test
def wrapping():
    W = ctrl('w'); m = lambda b, x, y, u='M': f'\x1b[<{b};{x};{y}{u}'
    line = 'one two three four five six seven eight nine ten eleven twelve'      # 51 columns, 36 of them for text
    put(line + '\n' + 'x' * 80 + '\nend\n'); t = Term([F], cols=51)
    eq(t.text()[:7], ['  1 one two three four five six seven', '    eight nine ten eleven twelve', '  2 ' + 'x' * 35, '    ' + 'x' * 35, '    ' + 'x' * 10, '  3 end', '  4'])
    t.keys(DOWN); eq((t.y, t.x), (1, 4)); assert 'Line 1/4' in t.status(), t.status()
    t.keys(RIGHT, UP); eq((t.y, t.x), (0, 5)); t.keys(END); eq((t.y, t.x), (1, 32)); t.keys(UP); eq((t.y, t.x), (0, 32))
    t.keys(DOWN, DOWN, DOWN, DOWN); eq((t.y, t.x), (4, 14)); t.keys(UP); eq((t.y, t.x), (3, 32))
    t.keys(m(0, 5, 2), m(0, 5, 2, 'm'), 'X'); eq(t.text()[1], '    Xeight nine ten eleven twelve'); eq((t.y, t.x), (1, 5))
    t.keys(BS, SL, SL); eq(t.selected(), 'n '); t.keys(W); assert 'not wrapped' in t.status(), t.status(); eq(t.text()[1], '  2 ' + 'x' * 36)
    t.keys(W); eq(t.text()[1], '    eight nine ten eleven twelve'); t.keys(CEND, QUIT, 'n'); eq(t.code(), 0)
    put(line); t = Term([F], cols=51); t.keys(END, *' and more', ' ' * 9); eq((t.y, t.x), (2, 4 + 13)); t.keys(SAVE, QUIT); eq(t.code(), 0); eq(get(), (line + ' and more' + ' ' * 9).encode())
    put('    ' + line + '\n\t' + 'x' * 40 + '\n' + ' ' * 30 + line[:13] + '\n'); t = Term([F], cols=51)       # as far in as the line began, half a row at most
    eq(t.text()[:6], ['  1     one two three four five six', '        seven eight nine ten eleven', '        twelve', '  2     ' + 'x' * 31, '        ' + 'x' * 9, '  3 ' + ' ' * 30 + 'one'])
    eq(t.text()[6:8], [' ' * 21 + 'two three', '  4']); t.keys(DOWN); eq((t.y, t.x), (1, 8)); t.keys(SR, SR, SR, SR, SR, SR); eq(t.selected(), 'seven ')
    t.keys(m(0, 5, 3), m(0, 5, 3, 'm'), 'X'); eq(t.text()[2], '        Xtwelve'); t.keys(DOWN, UP, UP); eq((t.y, t.x), (1, 9)); t.keys(CEND, QUIT, 'n'); eq(t.code(), 0)
    put('ab ' * 400 + '\n' + 'z\n' * 3); t = Term([F], rows=8, cols=51); page = lambda: [l[4:] for l in t.text()[:-1]]      # one line, longer than the screen
    t.keys(*[DOWN] * 9); eq((t.y, page()), (6, ['ab ' * 11 + 'ab'] * 7)); assert t.text()[0].startswith('    ab') and 'Line 1/' in t.status(), t.text()
    t.keys('\x1b[6~' * 9); eq(t.text()[t.y - 1:t.y + 1], ['  4 z', '  5']); t.keys('\x1b[5~' * 9); eq((t.y, t.text()[0][:6]), (0, '  1 ab'))
    t.keys(m(65, 5, 5)); eq(t.text()[0][:6], '    ab'); assert not t.shown; t.keys(m(64, 5, 5)); eq(t.text()[0][:6], '  1 ab'); assert t.shown; t.keys(QUIT); eq(t.code(), 0)
@test
def minimap():
    m = lambda b, x, y, u='M': f'\x1b[<{b};{x};{y}{u}'
    put('a' * 80 + '\n\n\n\n    b\n\tb\n' + 'x\n' * 394); t = Term([F], rows=22, cols=100, cwd=D); none = [' ' * 10] * 21
    cells, on = t.map(); eq(cells[:3], ['\u2809' * 10, '\u285c' + ' ' * 9, '\u2847' + ' ' * 9]); eq(on, [0, 1, 2, 3, 4, 5]); eq(t.text()[0], '  1 ' + 'a' * 80)
    t.keys(m(0, 95, 15)); eq(t.text()[0], ' 47 x'); assert not t.shown and 'Line 1/' in t.status(), t.status()      # a click shows the place, the cursor stays
    t.keys(m(32, 95, 16)); eq(t.text()[0], ' 70 x'); t.keys(m(32, 95, 9)); eq(t.text()[0], '  1 ' + 'a' * 80); t.keys(m(32, 95, 15), m(0, 95, 15, 'm'), m(32, 95, 18)); eq(t.text()[0], ' 47 x')
    on = t.map()[1]; t.keys(m(0, 95, on[0] + 1), m(0, 95, on[0] + 1, 'm')); eq(t.text()[0], ' 47 x'); t.keys(CEND); eq(t.map()[1][-1], 20)
    t.keys(CHOME, DEL * 4); eq(t.map()[0][0][-1], '\u2801'); t.keys(UNDO); eq(t.map()[0], cells)
    t.keys(ctrl('p'), 'zzzz'); t.searched(); eq(t.hits()[2], []); assert all(l[-1] in '╮│┤╯' for l in t.text()), t.text(); t.keys(ESC); eq(t.map()[0], cells)
    t.resize(22, 29); eq(t.map()[1], []); t.resize(22, 30); eq(t.map()[0], cells); assert t.map()[1]; t.keys(QUIT); eq(t.code(), 0)
    t = Term([F], cols=100, env={'TERM': 'linux'}); eq(t.map()[1], []); t.keys(QUIT); eq(t.code(), 0)
@test
def shortcuts():
    put('a\n')
    for cols in 60, 80, 100, 160:
        t = Term([F], cols=cols); s = t.top(); eq([k for k in 'SQFPZYXCVW' if '^' + k not in s], [], s); assert '^S Save' in s or cols < 80, s; assert re.search(r'\S $', s), s; eq((len(s), t.status().count('━')), (cols, 14))
        t.keys('\r'); eq(t.top(), s); assert '^' not in t.status() and t.status().endswith(' Line 2/3'), t.status(); t.keys(QUIT, 'n'); eq(t.code(), 0)
    eq([k for k in ('Quit', 'Find', 'Go to', 'Undo', 'Redo', 'Cut', 'Copy', 'Paste', 'Wrap') if k not in s], [], s)
    put('int a;\n', F + '.c'); t = Term([F + '.c'], cols=80); eq([k for k in 'SQFPZYXCVWOU␣' if '^' + k not in t.top()], [], t.top()); assert '^' not in t.status(), t.status()
    for rows, cols in (22, 60), (6, 80):        # no room beside the menu or no menu
        t.resize(rows, cols); assert '^' not in t.top() and all('^' + k in t.status() for k in 'SQFPZYXCVW'), (t.top(), t.status())
    t.resize(22, 80); assert '^S' in t.top() and '^' not in t.status(), (t.top(), t.status())
    t.resize(22, 160); assert t.top().rstrip().endswith('^O Definition ^U Usages ^␣ Complete'), t.top(); t.keys(QUIT); eq(t.code(), 0)
@test
def rescue():
    put('a\n'); t = Term([F]); t.keys('gerettet '); os.kill(t.pid, signal.SIGHUP); t.code()
    eq(get(f'{F}.{NAME}-save'), b'gerettet a\n'); eq(get(), b'a\n'); os.remove(f'{F}.{NAME}-save')
@test
def small_updates():
    put(''.join(f'int x{i} = {i}; /* k */\n' for i in range(100)), F + '.c'); t = Term([F + '.c'], rows=50, cols=120)
    n = t.bytes; t.keys('a'); assert t.bytes - n < 800, t.bytes - n; n = t.bytes; t.keys('b'); assert t.bytes - n < 300, t.bytes - n; t.keys(QUIT, 'n'); eq(t.code(), 0)
@test
def fuzz(seed):
    global KITTY
    ks = ['\x1b]11;rgb:ffff/ffff/ffff\x1b\\', '\x1b]11;rgb:00/00/00\x07', '\x1b[21~', '\x1be', '\x1bv', '\x1b[<0;9;1M\x1b[<0;9;1m', UP, DOWN, RIGHT, LEFT, HOME, END, SR, SL, SD, SEND, CR, CL, CHOME, CEND, DEL, BTAB, UNDO, REDO, COPY, CUT, PASTE, ALL, BS,
          '\r', '\r', '\t', '\x08', '\x1b[5~', '\x1b[6~', '\x1b[5;2~', '\x1b[1;2A', 'a', 'b ', '"', "'", '/*', '*/', 'ä', '漢', '👍🏽', '👨‍👩‍👧', '#', '(', 'int x = 1;',
          FIND + 'a\r', FIND + FIND + '\r', FIND + 'zz' + ESC, ctrl('g') + '7\r', ctrl('g') + '9' + ESC, ctrl('w'), ctrl('o'), ctrl('o'), ctrl('u'), '\x1b[24~', '\x1b[<16;8;3M\x1b[<16;8;3m', '\0', 'a\0', 'self.', 'x.', 'long words and more ' * 5, ctrl('p') + 'a' + DOWN + ESC, '*', '**', '_', '[t](u)', 'http://a.b/c ', '\x1b[<65;5;5M', '\x1b[<64;5;5M', '\x1b[200~x\r\n  y\x1b[201~', SAVE, '\x1b[1;3A', '\x1b[99;99;99z', '\x1bOq']
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    r = random.Random(seed); p = F + EXTS[seed]; KITTY = seed % 2 == 1
    put(open(__file__, 'rb').read()[:3000] if seed % 3 else 'a\n\tb "c\n/* d\n', p)
    os.mkdir(D + '/bin'); put('#!/bin/sh\n', D + '/bin/xdg-open'); os.chmod(D + '/bin/xdg-open', 0o755)
    start = lambda: Term([p], rows=r.randint(3, 20), cols=r.randint(8, 150), cwd=D, env={'PATH': D + '/bin:' + os.environ['PATH']})
    t = start()
    for i in range(60):
        for _ in range(6):
            x, y = r.randint(1, t.cols), r.randint(1, t.rows)
            k = r.choice(ks) if r.random() < .9 else f'\x1b[<{r.choice([0, 32])};{x};{y}M'
            t.send(kitty(k.encode()) if KITTY else k)
        t.pump(.03)
        if not t.alive: eq(t.code(), 0, f'seed {seed} step {i}'); t = start(); continue        # the keys can also mean to quit
        if i % 10 == 0:         # incremental drawing must equal a full redraw
            t.settle(); a = ([list(q) for q in t.all[0]], [list(q) for q in t.all[1]], t.shown and (t.y, t.x), [list(q) for q in t.all[2]])
            os.kill(t.pid, signal.SIGWINCH); t.settle(); b = (t.all[0], t.all[1], t.shown and (t.y, t.x), t.all[2])
            for l, m in zip(a[0], b[0]): eq(l, m, f'seed {seed} step {i}')
            for y in range(t.rows): eq((y, a[1][y]), (y, b[1][y]), f'seed {seed} step {i} inverse, {a[0][y]}')
            eq(a[2:], b[2:], f'seed {seed} step {i} cursor')
            assert t.bar or t.text()[0][:1] in '╭┌' or t.rows < 10 or t.cols < 40 or 'Line ' not in t.status(), t.text()[0]
        assert t.alive, f'seed {seed} step {i} died, status {os.waitpid(t.pid, 0)[1]}'
    for _ in range(70):         # out of prompts and of files opened on top, back from definitions
        t.settle(); t.keys(ESC); t.settle()
        if not t.alive: break
        t.keys('n')
    eq(t.code(), 0, f'seed {seed}')
EXTS = ['.c', '.py', '.rs', '.sh', '.md', '.html', '.yml', '.js', '.txt', '.toml', '.css', '.mk']
fuzz.args = range(len(EXTS))

def run(job):
    global D, F
    f, a = job
    what = f.__name__ + (f' {getattr(a, "__name__", a)}' if a is not None else '')
    D = tempfile.mkdtemp(prefix='cano-e2e-'); F = os.path.join(D, 'f.txt')
    t0 = time.time(); bad = ''
    try: f() if a is None else f(a)
    except AssertionError as e: bad = f'FAILED line {[x.lineno for x in traceback.extract_tb(e.__traceback__) if x.name != "eq"][-1]}: {e}'
    finally: shutil.rmtree(D)
    print(f'{what}: {bad or "ok"} ({time.time() - t0:.1f} s)', flush=True)
    return bool(bad)

if __name__ == '__main__':
    only, seed = sys.argv[2:], os.environ.get('SEED')
    jobs = [(f, a) for f in tests if not only or f.__name__ in only for a in getattr(f, 'args', [None]) if f is not fuzz or seed in (None, str(a))]
    jobs.sort(key=lambda j: j[0] not in (go_to, searching) and searching not in j)      # the longest ones first
    with multiprocessing.get_context('fork').Pool(int(os.environ.get('JOBS', 4 * os.cpu_count())), maxtasksperchild=1) as p:
        bad = sum(p.imap_unordered(run, jobs))
    print('e2e:', 'ok' if not bad else f'{bad} failed')
    sys.exit(bool(bad))
