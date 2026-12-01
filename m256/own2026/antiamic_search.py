"""h x h anti-amicable pair for the symmetric conference patch: N supported on X entries (+-1),
M = +-1 on X, +-2 on Y2, 0 on Y0; M M^T = M^T M = (x+4y) I, N N^T = N^T N = x I,
M N^T + N M^T = 0 and M^T N + N^T M = 0."""
import numpy as np, itertools as it, sys, json
h, x, y = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rows = []
for X in it.combinations(range(h), x):
    rest = [c for c in range(h) if c not in X]
    for Y in it.combinations(rest, y):
        for sx in it.product((1, -1), repeat=x):
            for sn in it.product((1, -1), repeat=x):
                for sy in it.product((1, -1), repeat=y):
                    m = np.zeros(h, int); n = np.zeros(h, int)
                    for c, a, b in zip(X, sx, sn): m[c] = a; n[c] = b
                    for c, a in zip(Y, sy): m[c] = 2 * a
                    if m @ n != 0: continue
                    rows.append((m, n))
CM = np.array([r[0] for r in rows]); CN = np.array([r[1] for r in rows])
print('rows', len(CM), flush=True)
sols = []
def rec(ch, idx):
    if len(ch) == h:
        M = CM[ch]; N = CN[ch]
        if np.array_equal(M.T @ M, (x + 4 * y) * np.eye(h, dtype=int)) and np.array_equal(N.T @ N, x * np.eye(h, dtype=int)) \
           and not np.any(M.T @ N + N.T @ M):
            sols.append((M, N)); return True
        return False
    for k in idx:
        m, n = CM[k], CN[k]
        keep = idx[(CM[idx] @ m == 0) & (CN[idx] @ n == 0) & (CM[idx] @ n + CN[idx] @ m == 0) & (idx > k)]
        if len(keep) < h - len(ch) - 1: continue
        if rec(ch + [k], keep): return True
    return False
idx = np.arange(len(CM))
for f in range(len(CM)):
    m, n = CM[f], CN[f]
    keep = idx[(CM @ m == 0) & (CN @ n == 0) & (CM @ n + CN @ m == 0) & (idx > f)]
    if rec([f], keep): break
if sols:
    M, N = sols[0]; print(M, '\n', N)
    json.dump(dict(h=h, x=x, y=y, M=M.tolist(), N=N.tolist()), open(f'antiamic_h{h}_x{x}_y{y}.json', 'w'))
else: print('none')
