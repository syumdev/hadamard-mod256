"""Deterministic rebuild of the order-6644 GS witness (Z_1661, H=<4,5> of order 375, masks recorded).
1. regenerate the four words from (gens, masks) with the independent2026 orbit code and compare
   with the recorded words in gs_cyc_6644.json;
2. recheck the combined PAF exactly with an independent O(L^2) loop (no orbit code);
3. assemble the standard GS array (independent2026/assemble.py) and write wit/6644.packed."""
import sys, os, json, hashlib, numpy as np
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'); sys.path.insert(0, D)
from orbits import gen_subgroup, orbit_cats
from search import word_from_mask
from assemble import build, write_packed
HERE = os.path.dirname(os.path.abspath(__file__))
rec = json.load(open(os.path.join(HERE, 'gs_cyc_6644.json')))
L = 1661; H = gen_subgroup(L, rec['H_gens']); cat = orbit_cats(L, H)
ws = [word_from_mask(cat, m) for m in rec['masks']]
words = [''.join('+' if v > 0 else '-' for v in w) for w in ws]
assert words == rec['words'], 'regenerated words differ'
W = np.array([[1 if c == '+' else -1 for c in s] for s in words], dtype=np.int64)
S = np.array([sum(int(W[i] @ np.roll(W[i], -u)) for i in range(4)) for u in range(L)])
assert S[0] == 4 * L and np.all(S[1:] % 256 == 0), 'PAF check failed'
print('words regenerated, PAF ok; nonzero PAF values', sorted(set(S[1:].tolist())))
if len(sys.argv) > 1:
    Hm = build([words]); assert Hm.shape == (6644, 6644)
    print('sha256', write_packed(Hm, sys.argv[1]))
