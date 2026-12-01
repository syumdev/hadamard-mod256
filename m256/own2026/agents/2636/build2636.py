"""Build MH_256(2636) = 588 + 4*(513-1): exact Paley I seed (q = 587) with corner F_4, rank-4
Goethals-Seidel patch K_4 (paper Prop. rank-2/4; Lean rank4_of_hadamard) on G = F_27 x F_19 (additive).
Words: patch_2636.json (found by rank4f.py: orbits of |H| = 117 in F_27^* x F_19^*, masks [154,154,0,58]).
Element order in the words: index a*19 + b, a = a0 + 3 a1 + 9 a2 (F_27 = Z_3^3 additively), b in Z_19.
Writes ../../wit/2636.packed (LSB-first, bit 1 = -1) and ../../wit/2636.cert.json."""
import json, hashlib, sys, pathlib, numpy as np
HERE = pathlib.Path(__file__).resolve().parent; OWN = HERE.parents[1]
sys.path.insert(0, str(OWN)); from build_dyadic import paley
rec = json.load(open(HERE / 'patch_2636.json'))
w = [np.array([1 if ch == '+' else -1 for ch in s], dtype=np.int64) for s in rec['words']]
p = 513
el = [(a, b) for a in range(27) for b in range(19)]
dig = lambda a: (a % 3, a // 3 % 3, a // 9)
und = lambda d: d[0] + 3 * d[1] + 9 * d[2]
ix = {e: i for i, e in enumerate(el)}
def sub(x, y):  # x - y
    return ix[(und(tuple((u - v) % 3 for u, v in zip(dig(x[0]), dig(y[0])))), (x[1] - y[1]) % 19)]
DIFF = np.array([[sub(el[y], el[x]) for y in range(p)] for x in range(p)])   # y - x
NEG = np.array([sub(el[ix[(0, 0)]], e) for e in el])
assert all(int(x.sum()) % 256 == 1 for x in w)
tot = sum(np.array([int(x @ x[DIFF[u]]) for u in range(p)]) for x in w)   # sum_y w(y) w(y+u)... check below
# direct PAF: sum_x w(x) w(x+u); DIFF[u][y] = y-u, so x@x[DIFF[u]] = sum_y w(y) w(y-u) (same multiset)
assert tot[ix[(0, 0)]] == 4 * p and all((tot[u] - (4 - 588)) % 256 == 0 for u in range(p) if u != ix[(0, 0)])
W = [x[DIFF] for x in w]                     # developed [w](x,y) = w(y-x)
Pi = np.zeros((p, p), dtype=np.int64); Pi[np.arange(p), NEG] = 1
W0, W1, W2, W3 = W
K = np.block([[W0, -W1 @ Pi, -W2 @ Pi, -W3 @ Pi],
              [W1 @ Pi, W0, -W3.T @ Pi, W2.T @ Pi],
              [W2 @ Pi, W3.T @ Pi, W0, -W1.T @ Pi],
              [W3 @ Pi, -W2.T @ Pi, W1.T @ Pi, W0]])
F4 = np.array([[1, -1, -1, -1], [1, 1, -1, 1], [1, 1, 1, -1], [1, -1, 1, 1]])
S = paley('I', 587); s = len(S); assert s == 588
# corner: find 4 rows/cols + signs with S-block equal F4 (Lemma corner; deterministic scan)
from build_dyadic import find_corner
import build_dyadic
X0 = find_corner(S, F4); corner = build_dyadic.CORNER
assert np.array_equal(X0[:4, :4], F4) and np.array_equal(X0 @ X0.T, s * np.eye(s, dtype=np.int64))
B, C, D = X0[:4, 4:], X0[4:, :4], X0[4:, 4:]
X = np.block([[K, np.repeat(B, p, axis=0)], [np.repeat(C, p, axis=1), D]]).astype(np.int8)
n = X.shape[0]; assert n == 2636 and np.all(np.abs(X) == 1)
Xf = X.astype(np.float64)
for G in (Xf @ Xf.T, Xf.T @ Xf):
    E = np.rint(G).astype(np.int64) - n * np.eye(n, dtype=np.int64); assert np.all(E % 256 == 0)
print('local Gram check OK (rows and columns), gcd', int(np.gcd.reduce(E.ravel())))
out = OWN / 'wit' / '2636.packed'
np.packbits(X < 0, axis=1, bitorder='little').tofile(out)
sha = hashlib.sha256(out.read_bytes()).hexdigest()
json.dump(dict(order=2636, construction='Lemma 4 inflation, rank-4 GS patch (Prop. rank-2/4, Lean rank4_of_hadamard)',
               seed='Paley I q=587 (order 588, exact)', corner=corner, t=4, group='F_27 x F_19 (additive), |G|=513',
               multiplier_subgroup_order=len(rec['H']), masks=rec['masks'], word_sums=[int(x.sum()) for x in w],
               combined_paf_values_nonzero=sorted(set(int(v) for i, v in enumerate(tot) if i != ix[(0, 0)])),
               words=rec['words'], word_index='a*19+b, a=a0+3a1+9a2', sha256_packed_rows=sha),
          open(OWN / 'wit' / '2636.cert.json', 'w'), indent=1)
print('wrote', out, sha)
