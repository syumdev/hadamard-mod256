"""Deterministic rebuild of the order-2284 GS witness (Z_571, H = <g^30> of order 19, g = 3).
1. regenerate the four words from the recorded masks with our own orbit code (prep571.py layout) and compare
   with gs_cyc_2284.json; 2. recheck the combined PAF with a direct O(L^2) loop; 3. assemble the standard GS
   array (independent2026/assemble.py) and write wit/2284.packed."""
import sys, os, json, numpy as np
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'); sys.path.insert(0, D)
from assemble import build, write_packed
HERE = os.path.dirname(os.path.abspath(__file__))
rec = json.load(open(os.path.join(HERE, 'gs_cyc_2284.json')))
L = 571; g = 3; hg = pow(g, 570 // 19, L); H = {pow(hg, k, L) for k in range(19)}
assert sorted(H) == rec['H'] and (L - 1) not in H
cat = -np.ones(L, dtype=np.int64); cat[0] = 0; c = 1
for x in range(1, L):
    if cat[x] < 0:
        for y in H: cat[x * y % L] = c
        c += 1
ws = [1 - 2 * ((m >> cat) & 1) for m in rec['masks']]
words = [''.join('+' if v > 0 else '-' for v in w) for w in ws]
assert words == rec['words'], 'regenerated words differ'
W = np.array(ws, dtype=np.int64)
S = np.array([sum(int(sum(W[i, x] * W[i, (x + u) % L] for x in range(L))) for i in range(4)) for u in range(L)])
assert S[0] == 4 * L and np.all(S[1:] % 256 == 0), 'PAF check failed'
print('words regenerated, PAF ok; nonzero PAF values', sorted(set(S[1:].tolist())))
if len(sys.argv) > 1:
    Hm = build([words]); assert Hm.shape == (2284, 2284)
    print('sha256', write_packed(Hm, sys.argv[1]))
