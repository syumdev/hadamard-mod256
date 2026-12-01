#!/usr/bin/env python3
"""Dyadic chains 6332 (seed 4284) and 12476 (seed 10428): step-1 seed corners on the kit Paley I
matrix and the step-2 corner inside the patch at shift 0 (rows/cols (i,0))."""
import json, os, sys, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); W = os.path.join(HERE, 'work')
sys.path.insert(0, os.path.join(W, 'r6')); os.chdir(os.path.join(W, 'r6'))
import verify as r6v
from dyadic_verify import skew
from export_cp import corner_indices
A = skew(8).astype(np.int64)
cp = json.load(open(os.path.join(HERE, 'cp_3004.json')))
B = np.array([[1 if cp['k'][i][j][0] == '+' else -1 for j in range(8)] for i in range(8)])
rows2, rs2, cols2, cs2 = corner_indices(B, A)
Ac = np.array([[rs2[k] * B[rows2[k], cols2[l]] * cs2[l] for l in range(8)] for k in range(8)])
assert np.array_equal(Ac, A)
out = {'step2': dict(rows=rows2, rs=rs2, cols=cols2, cs=cs2)}
for s in (10428,):
    H = r6v.paley(s, 'I', s - 1); r, rs, c, cs = corner_indices(H, A)
    out[str(s)] = dict(rows=r, rs=rs, cols=c, cs=cs)
json.dump(out, open(os.path.join(HERE, 'chain_corners.json'), 'w'))
print(out)
