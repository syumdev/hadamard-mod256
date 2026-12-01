"""8x8 coefficient search for the amicable lexicographic patch on F_3 x F_43 (b = 43):
entry types X (M,N in {+-1}), Y2 (M = +-2, N = 0), Y0 (M = N = 0); per row x X, y Y2, rest Y0.
Need M M^T = (x + 4y) I, N N^T = x I, M N^T = N M^T (then M M^T + 43 N N^T = (44x + 4y) I)."""
import numpy as np, itertools as it, sys, json
t = int(sys.argv[1]); x = int(sys.argv[2]); y = int(sys.argv[3])
rows = []
for pos in it.permutations(range(t), t):
    pass
cands_M, cands_N = [], []
for X in it.combinations(range(t), x):
    rest = [c for c in range(t) if c not in X]
    for Y in it.combinations(rest, y):
        for sx in it.product((1, -1), repeat=x):
            for sn in it.product((1, -1), repeat=x):
                for sy in it.product((1, -1), repeat=y):
                    m = np.zeros(t, dtype=np.int64); n = np.zeros(t, dtype=np.int64)
                    for c, a, b in zip(X, sx, sn): m[c] = a; n[c] = b
                    for c, a in zip(Y, sy): m[c] = 2 * a
                    cands_M.append(m); cands_N.append(n)
CM = np.array(cands_M); CN = np.array(cands_N)
print('candidates per row', len(CM), flush=True)
sol = None
def rec(chosen, idx):
    global sol
    if len(chosen) == t:
        sol = chosen; return True
    if len(chosen) == 0:
        order = [0]
    else:
        order = idx
    for k in order:
        m, n = CM[k], CN[k]
        keep = idx[(CM[idx] @ m == 0) & (CN[idx] @ n == 0) & (CM[idx] @ n == CN[idx] @ m)]
        # symmetry: rows in increasing candidate index
        keep = keep[keep > k]
        if len(keep) < t - len(chosen) - 1: continue
        if rec(chosen + [k], keep): return True
    return False
# first row fixed (column signed-permutation symmetry); try a few first rows of different shapes
for first in range(0, len(CM), max(1, len(CM) // 64)):
    idx = np.arange(len(CM))
    m, n = CM[first], CN[first]
    keep = idx[(CM @ m == 0) & (CN @ n == 0) & (CM @ n == CN @ m)]
    if rec([first], keep):
        break
if sol:
    M = CM[sol]; N = CN[sol]
    print('M\n', M, '\nN\n', N)
    print('MMt diag', np.diag(M @ M.T), 'offdiag0', np.count_nonzero(M @ M.T - np.diag(np.diag(M @ M.T))),
          'NNt', np.count_nonzero(N @ N.T - x * np.eye(t)), 'amic', np.count_nonzero(M @ N.T - N @ M.T))
    json.dump(dict(t=t, x=x, y=y, M=M.tolist(), N=N.tolist()), open(f'amicable_t{t}_x{x}_y{y}.json', 'w'))
else:
    print('no solution found')
