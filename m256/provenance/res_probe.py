import sys, time
from plan_infl import groups
from wordsearch import search
r = int(sys.argv[1]); pmax = int(sys.argv[2]); ts = [int(x) for x in sys.argv[3].split(',')]
extra = []
from sympy import factorint
for p in range(129, pmax + 1, 128):
    f = factorint(p)
    if len(f) == 1 and list(f.values())[0] == 1:
        for e in (32, 64):
            if (p - 1) % e == 0: extra.append((p, p, 1, e, 2))
for (p, a, b, ea, eb) in groups(pmax) + extra:
    for t in ts:
        t0 = time.time()
        h = search(a, b, t, r, ea, eb, maxwords=200000 if t == 2 else 4096)
        if h: print('HIT', p, a, b, ea, eb, t, h[0]['masks'], f'{time.time()-t0:.1f}s', flush=True)
