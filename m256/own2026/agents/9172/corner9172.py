"""Find the 14x14 seed corner for the 9172 amicable patch in Paley I q=2003 (order 2004) with cpp/cornerdfs.
Usage: corner9172.py pair.json out_corner.json [seed] [maxnodes]"""
import sys, json, pathlib, numpy as np
HERE = pathlib.Path(__file__).resolve().parent; ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
from build_dyadic import paley
from corner_dfs import find_c, apply
am = json.load(open(sys.argv[1])); out = sys.argv[2]
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 3; maxn = int(sys.argv[4]) if len(sys.argv) > 4 else 200000
M = np.array(am['M']); N = np.array(am['N']); t = len(M)
H = paley('I', 2003)
typ = np.where(N != 0, 'X', np.where(M != 0, 'Y2', 'Y0'))
A_fixed = np.where(typ == 'X', M, np.where(typ == 'Y2', M // 2, 1)); free = typ == 'Y0'
sol = find_c(H, A_fixed, free, seed=seed, maxnodes=maxn, timeout=6000)
if sol is None: raise SystemExit('corner not found')
X = apply(H, sol); A = X[:t, :t]
assert np.all(A[~free] == A_fixed[~free])
R, rs, C, cs = sol
json.dump(dict(order=9172, seed=['I', 2003], corner=dict(rows=R, cols=C, rowsigns=rs, colsigns=cs)), open(out, 'w'))
print('corner OK', sol)
