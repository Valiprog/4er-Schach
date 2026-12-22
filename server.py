# Vierer-Schach Server: Python 3, keine weiteren Pakete noetig.
# Der Server prueft jeden Zug selbst, verwaltet die Uhren, speichert Spiele in games.json
import json, os, random, secrets, hashlib, socket, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

PORT = int(os.environ.get('PORT', 8000))
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.environ.get('DATA_FILE', os.path.join(HERE, 'games.json'))
LOCK = threading.RLock()
GAMES, SC = {}, {}
MAXAGE = 7 * 24 * 3600 * 1000      # Spiele ohne Aktivitaet werden nach 7 Tagen geloescht
LOBBYAGE = 24 * 3600 * 1000        # nie gestartete Lobbys nach 1 Tag

# ---------------- Schach-Engine (gleiche Regeln wie im Browser) ----------------
N = 14
D = ((0, 1), (1, 0), (0, -1), (-1, 0))
KN = ((1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1))
KG = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1))
KS = ((7, 0), (0, 6), (6, 13), (13, 7))
RS = (((3, 0), (10, 0)), ((0, 10), (0, 3)), ((10, 13), (3, 13)), ((13, 3), (13, 10)))
KS1 = {0: (7, 3), 2: (7, 10)}
RS1 = {0: ((3, 3), (10, 3)), 2: ((3, 10), (10, 10))}

def ksf(S, p): return KS1[p] if S['m1'] else KS[p]
def rsf(S, p): return RS1[p] if S['m1'] else RS[p]
def ok(S, x, y):
    if S['m1']: return 3 <= x <= 10 and 3 <= y <= 10
    return 0 <= x < N and 0 <= y < N and not ((x < 3 or x > 10) and (y < 3 or y > 10))
def prm(S, x, y, p):
    if S['m1']: return y == 10 if p == 0 else y == 3
    return (y == 7, x == 7, y == 6, x == 6)[p]
def pstart(S, x, y, p):
    if S['m1']: return y == 4 if p == 0 else y == 9
    return (y == 1, x == 1, y == 12, x == 12)[p]
def at(S, x, y): return S['b'][y * N + x] if ok(S, x, y) else None

def init(m1):
    b = [None] * 196
    row = 'RNBQKBNR'
    if m1:
        for i in range(8):
            b[3 * N + 3 + i] = (0, row[i]); b[4 * N + 3 + i] = (0, 'P')
            b[10 * N + 3 + i] = (2, row[i]); b[9 * N + 3 + i] = (2, 'P')
        return b
    for p in range(4):
        for i in range(8):
            for t, o in ((row[i], 0), ('P', 1)):
                x, y = 3 + i, o
                for _ in range(p): x, y = y, 13 - x
                b[y * N + x] = (p, t)
    return b

def att(S, x, y, me):
    b, el = S['b'], S['el']
    def live(q): return q is not None and q[0] != me and q[0] not in el
    for d, e in KN:
        q = at(S, x + d, y + e)
        if live(q) and q[1] == 'N': return True
    for d, e in KG:
        q = at(S, x + d, y + e)
        if live(q) and q[1] == 'K': return True
    for p in range(4):
        if p == me or p in el: continue
        dx, dy = D[p]; nx, ny = abs(dy), abs(dx)
        for s in (1, -1):
            q = at(S, x - dx + s * nx, y - dy + s * ny)
            if q is not None and q[0] == p and q[1] == 'P': return True
    for d, e in KG:
        dg = bool(d and e); k = 1
        while True:
            X, Y = x + d * k, y + e * k
            if not ok(S, X, Y): break
            q = b[Y * N + X]
            if q is not None:
                if live(q) and (q[1] == 'Q' or q[1] == ('B' if dg else 'R')): return True
                break
            k += 1
    return False

def pm(S, x, y):
    b = S['b']; c = b[y * N + x]; p = c[0]; t = c[1]; o = []
    def can(X, Y):
        if not ok(S, X, Y): return False
        q = b[Y * N + X]
        return q is None or (q[0] != p and q[1] != 'K')
    def emp(X, Y): return ok(S, X, Y) and b[Y * N + X] is None
    if t == 'P':
        dx, dy = D[p]; nx, ny = abs(dy), abs(dx)
        if emp(x + dx, y + dy):
            o.append((x + dx, y + dy))
            if pstart(S, x, y, p) and emp(x + 2 * dx, y + 2 * dy): o.append((x + 2 * dx, y + 2 * dy))
        e = S['ep']
        for s in (1, -1):
            X, Y = x + dx + s * nx, y + dy + s * ny
            if ok(S, X, Y):
                q = b[Y * N + X]
                if (q is not None and q[0] != p and q[1] != 'K') or (
                        q is None and e and e['x'] == X and e['y'] == Y
                        and b[e['py'] * N + e['px']] is not None and b[e['py'] * N + e['px']][0] != p):
                    o.append((X, Y))
    elif t in 'NK':
        for d, e in (KN if t == 'N' else KG):
            if can(x + d, y + e): o.append((x + d, y + e))
    else:
        for d, e in KG:
            dg = bool(d and e)
            if (t == 'B' and not dg) or (t == 'R' and dg): continue
            k = 1
            while True:
                X, Y = x + d * k, y + e * k
                if not ok(S, X, Y): break
                if b[Y * N + X] is None:
                    o.append((X, Y)); k += 1; continue
                if can(X, Y): o.append((X, Y))
                break
    return o

def mk(S, x1, y1, x2, y2, pr=None):
    b = S['b']; c = b[y1 * N + x1]; cap = b[y2 * N + x2]; ep = None; ei = 0
    if c[1] == 'P' and x1 != x2 and y1 != y2 and cap is None and S['ep'] and S['ep']['x'] == x2 and S['ep']['y'] == y2:
        ei = S['ep']['py'] * N + S['ep']['px']; ep = b[ei]; b[ei] = None
    if c[1] == 'K' and max(abs(x2 - x1), abs(y2 - y1)) == 2:
        dx = (x2 > x1) - (x2 < x1); dy = (y2 > y1) - (y2 < y1); X, Y = x1 + dx, y1 + dy
        while ok(S, X, Y) and b[Y * N + X] is None: X += dx; Y += dy
        if ok(S, X, Y):
            b[(y1 + dy) * N + x1 + dx] = b[Y * N + X]; b[Y * N + X] = None
    b[y1 * N + x1] = None
    b[y2 * N + x2] = (c[0], pr if pr in ('R', 'B', 'N', 'Q') else 'Q') if (c[1] == 'P' and prm(S, x2, y2, c[0])) else c
    return (c, cap, ep, ei)

def un(S, x1, y1, x2, y2, u):
    b = S['b']; b[y1 * N + x1] = u[0]; b[y2 * N + x2] = u[1]
    if u[2] is not None: b[u[3]] = u[2]

def kp(b, p):
    for i, q in enumerate(b):
        if q is not None and q[0] == p and q[1] == 'K': return (i % N, i // N)
    return (0, 0)

def cast(S, p):
    kx, ky = ksf(S, p); b = S['b']; k = b[ky * N + kx]; r = []
    if k is None or k[0] != p or k[1] != 'K' or (ky * N + kx) in S['cl'] or att(S, kx, ky, p): return r
    for rx, ry in rsf(S, p):
        R = b[ry * N + rx]
        if R is None or R[0] != p or R[1] != 'R' or (ry * N + rx) in S['cl']: continue
        dx = (rx > kx) - (rx < kx); dy = (ry > ky) - (ry < ky); free = True; X, Y = kx + dx, ky + dy
        while (X, Y) != (rx, ry):
            if b[Y * N + X] is not None: free = False
            X += dx; Y += dy
        if free and not att(S, kx + dx, ky + dy, p) and not att(S, kx + 2 * dx, ky + 2 * dy, p):
            r.append((kx + 2 * dx, ky + 2 * dy))
    return r

def lf(S, x, y):
    b = S['b']; c = b[y * N + x]; r = []
    for X, Y in pm(S, x, y):
        u = mk(S, x, y, X, Y); kx, ky = kp(b, c[0])
        if not att(S, kx, ky, c[0]): r.append((X, Y))
        un(S, x, y, X, Y, u)
    if c[1] == 'K':
        ks = ksf(S, c[0])
        if x == ks[0] and y == ks[1]: r.extend(cast(S, c[0]))
    return r

def allm(S, p, first=False):
    r = []
    for i, c in enumerate(S['b']):
        if c is not None and c[0] == p:
            l = lf(S, i % N, i // N)
            if l:
                if first: return True
                r.extend((i % N, i // N, X, Y) for X, Y in l)
    return False if first else r

def adv(S, last):
    for k in range(1, 5):
        p = (last + k) % 4
        if p in S['el']: continue
        if 4 - len(S['el']) <= 1:
            S['t'] = -1; S['win'] = p; return
        if not allm(S, p, True):
            if S['m1'] and not att(S, *kp(S['b'], p), p):
                S['t'] = -1; S['draw'] = True; return
            S['el'].add(p); continue
        S['t'] = p; return
    S['t'] = -1

def build(g):
    m1 = g['m'] == '1'
    S = {'b': init(m1), 'el': set(), 't': 0, 'win': None, 'draw': False, 'last': None, 'cl': set(), 'ep': None, 'm1': m1}
    for p in range(4):
        if str(p) not in g['s'] or (m1 and p % 2): S['el'].add(p)
    l = -1; mv = g['moves']; rs = g['rs']
    for i in range(len(mv) + 1):
        for p in range(4):
            if rs.get(str(p)) == i: S['el'].add(p)
        if i < len(mv):
            m = mv[i]
            mk(S, m['x1'], m['y1'], m['x2'], m['y2'], m.get('pr'))
            S['cl'].add(m['y1'] * N + m['x1']); S['cl'].add(m['y2'] * N + m['x2'])
            pc = S['b'][m['y2'] * N + m['x2']]
            if pc and pc[1] == 'P' and (abs(m['x2'] - m['x1']) == 2 or abs(m['y2'] - m['y1']) == 2):
                S['ep'] = {'x': (m['x1'] + m['x2']) // 2, 'y': (m['y1'] + m['y2']) // 2, 'px': m['x2'], 'py': m['y2']}
            else:
                S['ep'] = None
            l = m['p']; S['last'] = m; adv(S, l)
    adv(S, l)
    return S

# ---------------- Spielverwaltung ----------------
def now(): return int(time.time() * 1000)

def save():
    try:
        tmp = DATA + '.tmp'
        with open(tmp, 'w') as f: json.dump(GAMES, f)
        os.replace(tmp, DATA)
    except Exception as e:
        print('Speichern fehlgeschlagen:', e)

def state(g):
    if g['id'] not in SC: SC[g['id']] = build(g)
    return SC[g['id']]

def commit(g, oldt=None):
    SC.pop(g['id'], None)
    S = state(g)
    if oldt is not None and S['t'] != oldt: g['ts'] = now()
    g['v'] += 1; g['a'] = now()
    save()

def seats(g):
    return [p for p in ((0, 2) if g['m'] == '1' else (0, 1, 2, 3)) if str(p) in g['s']]

def need(g): return (0, 2) if g['m'] == '1' else (0, 1, 2, 3)

def startround(g):
    g['moves'] = []; g['rs'] = {}; g['rdy'] = {}
    g['clk'] = {str(p): g['tl']['t'] * 1000 for p in range(4)}
    g['ts'] = now(); SC.pop(g['id'], None)

def left_ms(g, S):
    tl = g['tl']; el = now() - g['ts']
    base = tl['t'] * 1000 if tl['k'] == 'move' else g['clk'].get(str(S['t']), 0)
    return base - el

def timeout(g):
    S = state(g); p = S['t']
    g['rs'][str(p)] = len(g['moves'])
    commit(g, p)
    g['ts'] = now()

def seat_of(g, pid):
    for p in need(g):
        s = g['s'].get(str(p))
        if s and s['id'] == pid: return p
    return -1

def do_act(g, pid, a, o):
    started = g['started']; host = g['host'] == pid
    p = seat_of(g, pid)
    if a == 'join':
        if started: return 'Das Spiel läuft schon.'
        q = int(o.get('p', -1))
        if q not in need(g): return 'Ungültiger Platz.'
        if str(q) in g['s']: return 'Der Platz ist schon belegt.'
        if p >= 0: return 'Du sitzt schon.'
        g['s'][str(q)] = {'id': pid, 'name': (str(o.get('name') or 'Spieler'))[:16]}
        commit(g); return None
    if a == 'leave':
        if started or p < 0: return 'Nicht möglich.'
        del g['s'][str(p)]; commit(g); return None
    if a == 'set':
        if not host or started: return 'Nur der Ersteller kann das vor dem Start ändern.'
        if o.get('m') in ('1', '4'): g['m'] = o['m']
        tl = o.get('tl')
        if isinstance(tl, dict):
            k = 'game' if tl.get('k') == 'game' else 'move'
            t = int(float(tl.get('t', 30))); inc = int(float(tl.get('inc', 0)))
            if k == 'game': t = min(3600, max(60, t)); inc = min(60, max(0, inc))
            else: t = min(300, max(5, t)); inc = 0
            g['tl'] = {'k': k, 't': t, 'c': 1 if tl.get('c') else 0, 'inc': inc}
        commit(g); return None
    if a == 'start':
        if not host or started: return 'Nur der Ersteller kann starten.'
        if not all(str(q) in g['s'] for q in need(g)): return 'Es müssen alle Plätze besetzt sein.'
        g['started'] = True; startround(g); commit(g); return None
    if not started: return 'Das Spiel hat noch nicht begonnen.'
    S = state(g)
    if a == 'move':
        if p < 0: return 'Du sitzt nicht am Tisch.'
        if S['t'] < 0: return 'Das Spiel ist beendet.'
        if S['t'] != p: return 'Du bist nicht am Zug.'
        if left_ms(g, S) <= 0:
            timeout(g); return 'Zeit abgelaufen.'
        try: x1, y1, x2, y2 = (int(o[k]) for k in ('x1', 'y1', 'x2', 'y2'))
        except Exception: return 'Ungültiger Zug.'
        if (x1, y1, x2, y2) not in allm(S, p): return 'Dieser Zug ist nicht erlaubt.'
        c = S['b'][y1 * N + x1]
        m = {'i': len(g['moves']), 'p': p, 'x1': x1, 'y1': y1, 'x2': x2, 'y2': y2}
        if c[1] == 'P' and prm(S, x2, y2, p) and o.get('pr') in ('Q', 'R', 'B', 'N'): m['pr'] = o['pr']
        if g['tl']['k'] == 'game':
            g['clk'][str(p)] = max(0, g['clk'][str(p)] - (now() - g['ts'])) + g['tl']['inc'] * 1000
        g['moves'].append(m); g['ts'] = now(); commit(g); return None
    if a == 'resign':
        if p < 0 or p in S['el'] or S['t'] < 0: return 'Nicht möglich.'
        g['rs'][str(p)] = len(g['moves']); commit(g, S['t']); return None
    if a == 'rdy':
        if p < 0 or S['t'] >= 0: return 'Nicht möglich.'
        g['rdy'][str(p)] = not g['rdy'].get(str(p), False)
        st = seats(g)
        if all(g['rdy'].get(str(q)) for q in st):
            players = [g['s'][str(q)] for q in st]; random.shuffle(players)
            for q, pl in zip(st, players): g['s'][str(q)] = pl
            g['rn'] += 1; startround(g)
        commit(g); return None
    return 'Unbekannte Aktion.'

def cleanup():
    t = now(); dead = [i for i, g in GAMES.items()
                       if t - g['a'] > MAXAGE or (not g['started'] and t - g['a'] > LOBBYAGE)]
    for i in dead: GAMES.pop(i, None); SC.pop(i, None)
    if dead: save()
    return len(dead)

def ticker():
    last = 0
    while True:
        time.sleep(0.4)
        try:
            with LOCK:
                for g in list(GAMES.values()):
                    if g['started']:
                        S = state(g)
                        if S['t'] >= 0 and left_ms(g, S) <= 0: timeout(g)
                if time.time() - last > 60: cleanup(); last = time.time()
        except Exception as e:
            print('Fehler im Timer:', e)

def load():
    try:
        with open(DATA) as f: GAMES.update(json.load(f))
        print('%d gespeicherte Spiele geladen.' % len(GAMES))
    except Exception: pass
    cleanup()

# ---------------- HTTP ----------------
def pid_of(tok): return hashlib.sha256(('v4:' + tok).encode()).hexdigest()[:10]

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def send(self, code, body, ctype):
        self.send_response(code); self.send_header('Content-Type', ctype)
        self.send_header('Content-Length', str(len(body))); self.send_header('Cache-Control', 'no-store')
        self.end_headers(); self.wfile.write(body)
    def js(self, o, code=200): self.send(code, json.dumps(o).encode(), 'application/json')
    def do_GET(self):
        if self.path.split('?')[0] in ('/', '/index.html'):
            with open(os.path.join(HERE, 'index.html'), 'rb') as f: self.send(200, f.read(), 'text/html; charset=utf-8')
        else: self.send(404, b'not found', 'text/plain')
    def do_POST(self):
        try:
            req = json.loads(self.rfile.read(int(self.headers.get('Content-Length', 0))) or b'{}')
            path = self.path; tok = str(req.get('tok') or '')
            with LOCK:
                if path == '/api/me':
                    if len(tok) < 8: return self.js({'error': 'tok'}, 400)
                    return self.js({'pid': pid_of(tok)})
                if path == '/api/get':
                    g = GAMES.get(str(req.get('gid')))
                    if g is None: return self.js({'now': now(), 'v': 0, 'g': None})
                    if g['v'] > int(req.get('v', -1)): return self.js({'now': now(), 'v': g['v'], 'g': g})
                    return self.js({'now': now(), 'v': g['v']})
                if len(tok) < 8: return self.js({'error': 'Ungültige Sitzung.'})
                pid = pid_of(tok)
                if path == '/api/new':
                    if len(GAMES) > 500: return self.js({'error': 'Server ist voll.'})
                    gid = ''.join(secrets.choice('abcdefghijklmnopqrstuvwxyz0123456789') for _ in range(6))
                    t = now()
                    GAMES[gid] = {'id': gid, 'host': pid, 'started': False, 's': {}, 'rs': {}, 'moves': [], 'rdy': {},
                                  'tl': {'k': 'move', 't': 30, 'c': 0, 'inc': 0}, 'm': '4', 'clk': {}, 'ts': 0,
                                  'rn': 0, 'c': t, 'a': t, 'v': 1}
                    save(); return self.js({'gid': gid})
                if path == '/api/act':
                    g = GAMES.get(str(req.get('gid')))
                    if g is None: return self.js({'error': 'Spiel nicht gefunden.'})
                    err = do_act(g, pid, str(req.get('a')), req)
                    return self.js({'error': err} if err else {'ok': 1})
            self.send(404, b'', 'text/plain')
        except Exception as e:
            print('Fehler:', e); self.send(400, b'bad request', 'text/plain')

def lan_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try: s.connect(('10.255.255.255', 1)); return s.getsockname()[0]
    except Exception: return '127.0.0.1'
    finally: s.close()

if __name__ == '__main__':
    load()
    threading.Thread(target=ticker, daemon=True).start()
    print('Vierer-Schach laeuft. Im Browser oeffnen:\n\n    http://%s:%d\n\nZum Beenden: Strg+C' % (lan_ip(), PORT))
    ThreadingHTTPServer(('0.0.0.0', PORT), H).serve_forever()
