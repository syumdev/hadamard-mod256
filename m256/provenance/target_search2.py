import sys, json, time
from sympy import factorint
from plan_infl import paley
from search4 import search4
def fams(p):
    f = factorint(p)
    if any(e > 1 for e in f.values()) or len(f) != 2: return []
    a, b = sorted(f); L = []
    for ea in (2, 3, 4, 6):
        for eb in (2, 3, 4, 6):
            if (a - 1) % ea or (b - 1) % eb: continue
            if (ea + 1) * (eb + 1) <= 20: L.append((a, b, ea, eb))
    return L
N = int(sys.argv[1]); r = N % 256; cands = []
for t in (2, 4):
    p = 129
    while N - t * (p - 1) >= 8:
        s = N - t * (p - 1); sd = paley(s)
        if sd:
            for f in fams(p): cands.append((p, t, s, sd[0], f))
        p += 128
cands.sort(key=lambda c: ((c[4][2] + 1) * (c[4][3] + 1), c[0]))
print(N, r, len(cands), 'candidates', flush=True)
for (p, t, s, sd, (a, b, ea, eb)) in cands:
    t0 = time.time()
    w, n = search4(a, b, r, ea, eb, t)
    print(' try', p, a, b, ea, eb, t, s, sd, 'words', n, 'HIT' if w else '-', f'{time.time()-t0:.1f}s', flush=True)
    if w:
        spec = dict(order=N, a=a, b=b, ea=ea, eb=eb, t=t, residue=r, s=s, seed_type=sd[0], q=sd[1],
                    words=[''.join('+' if v == 1 else '-' for v in x.ravel()) for x in w[0]],
                    word_source='m256/provenance/search4.py: cyclotomic cells e=(%d,%d) on Z_%d x Z_%d' % (ea, eb, a, b))
        json.dump(spec, open(f'specs/{N}.json', 'w')); print('FOUND', N, p, t, s, sd); break
