import sys, json, time
from sympy import factorint
from plan_infl import paley
from run_atlas import fams  # noqa
from wordsearch import search
N = int(sys.argv[1]); r = N % 256; found = None
cands = []
for t in (2, 4):
    p = 129
    while N - t * (p - 1) >= 8:
        s = N - t * (p - 1); sd = paley(s)
        if sd:
            for f in fams(p):
                if f[1] == 1: continue  # single prime: atlas shows only residues 0..16
                cands.append((p, t, s, sd[0], f))
        p += 128
cands.sort(key=lambda c: ((c[4][2] + 1) * (c[4][3] + 1), c[0]))
print(N, r, len(cands), 'candidates', flush=True)
for (p, t, s, sd, (a, b, ea, eb)) in cands:
    t0 = time.time()
    h = []
    for sd_ in range(1 if t == 2 else 6):
        h = search(a, b, t, r, ea, eb, maxwords=200000 if t == 2 else 2500, seed=sd_)
        if h: break
    print(' try', p, a, b, ea, eb, t, s, sd, 'hit' if h else '-', f'{time.time()-t0:.1f}s', flush=True)
    if h:
        found = dict(h[0], order=N, s=s, seed_type=sd[0], q=sd[1]); break
if found:
    json.dump(found, open(f'plans/{N}.json', 'w')); print('FOUND', N, found['p'], found['t'], found['s'])
