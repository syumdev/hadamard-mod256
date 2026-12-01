"""Exhaustive 4-word search: sum of PAFs = 0 mod 256 at all 7 orbit reps (e=14 on F_659),
words with value +1 at 0 (negation symmetry), organised by |row sum| classes that satisfy the
necessary condition sum r_i^2 = 2636 (mod 94*256)."""
import numpy as np, itertools as it, json, sys, time
d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'paf_e14.npz')
P, r = d['P'], d['r']; e = int(sys.argv[2]) if len(sys.argv) > 2 else 14
import os; q=int(os.environ.get('Q',659)); n=4*q
negin = ((q-1)//e) % 2 == 0
orbsz = (q-1)//e if negin else 2*((q-1)//e)
MOD = orbsz * 256
idx = np.arange(len(P)); idx = idx[(idx & 1) == 0]
absr = np.abs(r[idx]); vals = sorted(set(absr.tolist()))
cls = {v: idx[absr == v] for v in vals}
Pm = (P % 256).astype(np.int64)
W = np.array([1 << (8 * k) for k in range(P.shape[1])], dtype=np.int64)
def key(X): return (X % 256) @ W
combos = [c for c in it.combinations_with_replacement(vals, 4) if (sum(x * x for x in c) - n) % MOD == 0]
print('orbit size', orbsz, 'classes', {v: len(cls[v]) for v in vals}, 'admissible |r| combos', len(combos), flush=True)
sols = []; t0 = time.time()
for c in combos:
    a, b, cc, dd = c
    A, B = cls[a], cls[b]; C, D = cls[cc], cls[dd]
    I, J = np.meshgrid(A, B, indexing='ij'); I = I.ravel(); J = J.ravel()
    k1 = key(Pm[I] + Pm[J])
    K, L = np.meshgrid(C, D, indexing='ij'); K = K.ravel(); L = L.ravel()
    k2 = key(-(Pm[K] + Pm[L]))
    common, i1, i2 = np.intersect1d(k1, k2, return_indices=True)
    print(c, len(k1), len(k2), 'hits', len(common), f'{time.time()-t0:.0f}s', flush=True)
    for x, y in zip(i1[:5], i2[:5]):
        q4 = [int(I[x]), int(J[x]), int(K[y]), int(L[y])]
        assert np.all(sum(P[m] for m in q4) % 256 == 0)
        sols.append(dict(rows=[int(r[m]) for m in q4], masks=q4))
    if sols and not os.environ.get('ALL'): break
json.dump(sols, open(f'sols_e{e}.json', 'w'))
print('solutions', len(sols))
