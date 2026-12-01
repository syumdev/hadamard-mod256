"""Precompute orbit data for GS on Z_571 with H = <g^((570)/h)> (g primitive root 3): cats, class reps,
intersection counts N[r][i][j] = #{x in cat i : x + u_r in cat j}.  Writes z571_h<h>.bin for sa571.c
(int32: c, R, then R*c*c counts) and z571_h<h>.json (cat array, reps)."""
import sys, json, numpy as np, sympy as sp
L = 571; h = int(sys.argv[1]); g = sp.primitive_root(L); hg = pow(g, (L - 1) // h, L)
H = {pow(hg, k, L) for k in range(h)}; assert len(H) == h and (L - 1) not in H
cat = -np.ones(L, dtype=np.int64); c = 1; cat[0] = 0
for x in range(1, L):
    if cat[x] < 0:
        for y in H: cat[x * y % L] = c
        c += 1
Hn = H | {L - y for y in H}; seen = set(); reps = []
for x in range(1, L):
    if x not in seen: reps.append(x); seen |= {x * y % L for y in Hn}
xs = np.arange(L); R = len(reps)
N = np.zeros((R, c, c), dtype=np.int32)
for r, u in enumerate(reps): np.add.at(N[r], (cat, cat[(xs + u) % L]), 1)
with open(f'z571_h{h}.bin', 'wb') as f: np.array([c, R], dtype=np.int32).tofile(f); N.tofile(f)
json.dump(dict(L=L, h=h, g=int(g), H=sorted(H), cat=cat.tolist(), reps=reps), open(f'z571_h{h}.json', 'w'))
print('h', h, 'cats', c, 'classes', R)
