"""For each target order N find a rank-2/4 cyclotomic word system over G (|G| = 1 mod 128)
and a Paley I/II seed s (q prime) with N = s + t(|G| - 1). Writes plan_infl.json."""
import json, sys, time
from sympy import isprime, factorint
from wordsearch import search

def isppow(q):
    if q < 2: return False
    f = factorint(q); return len(f) == 1

def paley(s, allow_pp=True):
    out = []
    ok = (lambda q: isprime(q)) if not allow_pp else isppow
    if s >= 4 and ok(s - 1) and (s - 1) % 4 == 3: out.append(('I', s - 1))
    if s % 2 == 0 and s >= 6 and ok(s // 2 - 1) and (s // 2 - 1) % 4 == 1: out.append(('II', s // 2 - 1))
    out.sort(key=lambda x: not isprime(x[1]))
    return out

def groups(pmax):
    out = []
    for p in range(129, pmax + 1, 128):
        f = factorint(p)
        if any(e > 1 for e in f.values()): continue
        ps = sorted(f)
        if len(ps) == 1:
            for e in (2, 4, 8, 16):
                if (p - 1) % e == 0: out.append((p, ps[0], 1, e, 2))
        elif len(ps) == 2:
            a, b = ps
            out.append((p, a, b, 2, 2))
            if (b - 1) % 4 == 0: out.append((p, a, b, 2, 4))
            if (a - 1) % 4 == 0: out.append((p, a, b, 4, 2))
            if (a - 1) % 4 == 0 and (b - 1) % 4 == 0: out.append((p, a, b, 4, 4))
    return out

def plan(N, pmax=23000, cache={}):
    r = N % 256
    for (p, a, b, ea, eb) in groups(pmax):
        for t in (2, 4):
            s = N - t * (p - 1)
            if s < 8: continue
            seeds = paley(s)
            if not seeds: continue
            key = (a, b, ea, eb, t, r)
            if key not in cache:
                cache[key] = search(a, b, t, r, ea, eb)
            if cache[key]:
                h = cache[key][0]
                return dict(h, order=N, s=s, seed_type=seeds[0][0], q=seeds[0][1])
    return None

if __name__ == '__main__':
    Ns = [int(x) for x in sys.argv[1:]]
    out = {}
    try: out = json.load(open('plan_infl.json'))
    except Exception: pass
    for N in Ns:
        t0 = time.time(); h = plan(N)
        print(N, N % 256, None if h is None else (h['a'], h['b'], h['ea'], h['eb'], h['t'], h['s'], h['seed_type'], h['q'], h['masks']), f'{time.time()-t0:.1f}s', flush=True)
        if h: out[str(N)] = h
        json.dump(out, open('plan_infl.json', 'w'))
