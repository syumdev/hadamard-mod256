"""M = A (x) H + B (x) S with H = I + S skew Hadamard of order 4 (S skew conference, S S^T = 3I),
N = I_m (x) H.  Exhaustive over A (diag +-1, off-diag 0/+-2), B (0/+-2), arbitrary sign patterns,
per row a A-blocks and b B-blocks off the diagonal.  Full check of t x t conditions."""
import numpy as np, itertools as it, sys, json
m, a, b, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
S = np.array([[0, 1, 1, 1], [-1, 0, 1, -1], [-1, -1, 0, 1], [-1, 1, -1, 0]])
assert np.array_equal(S @ S.T, 3 * np.eye(4, dtype=int)) and np.array_equal(S.T, -S)
H = np.eye(4, dtype=int) + S; k = 4
y = 4 * a + 3 * b; c = 4 + 4 * y; t = 4 * m; Nm = np.kron(np.eye(m, dtype=int), H)
cnt = 0
offd = [(i, j) for i in range(m) for j in range(m) if i != j]
for Asel in it.product(range(3), repeat=0): pass
# per row choose which off-diagonal columns are A and which B (not necessarily symmetric)
rowopts = []
for i in range(m):
    others = [j for j in range(m) if j != i]
    opts = []
    for Acols in it.combinations(others, a):
        rest = [j for j in others if j not in Acols]
        for Bcols in it.combinations(rest, b):
            opts.append((Acols, Bcols))
    rowopts.append(opts)
def rows_for(i):
    for Acols, Bcols in rowopts[i]:
        for sa in it.product((1, -1), repeat=a):
            for sb in it.product((1, -1), repeat=b):
                for d in (1, -1):
                    ra = np.zeros(m, int); rb = np.zeros(m, int); ra[i] = d
                    for j, s in zip(Acols, sa): ra[j] = 2 * s
                    for j, s in zip(Bcols, sb): rb[j] = 2 * s
                    yield ra, rb
cands = [[np.hstack([np.kron(ra[None, :], H), ]) for ra, rb in []] for i in range(m)]
cands = []
for i in range(m):
    L = []
    for ra, rb in rows_for(i):
        R = np.kron(ra[None, :], H) + np.kron(rb[None, :], S)   # 4 x t block row
        if np.array_equal(R @ R.T, c * np.eye(4, dtype=int)):
            L.append(R)
    cands.append(L)
print('cands per block row', [len(L) for L in cands], flush=True)
def rec(i, chosen):
    if i == m: return chosen
    Ni = Nm[4 * i:4 * i + 4]
    for R in cands[i]:
        ok = True
        for j, P in enumerate(chosen):
            Nj = Nm[4 * j:4 * j + 4]
            if np.any(R @ P.T) or not np.array_equal(R @ Nj.T, Ni @ P.T): ok = False; break
        if ok:
            r = rec(i + 1, chosen + [R])
            if r: return r
    return None
sol = rec(0, [])
if sol:
    M = np.vstack(sol)
    ok = np.array_equal(M @ M.T, c * np.eye(t, dtype=int)) and np.array_equal(M @ Nm.T, Nm @ M.T)
    print('FOUND', ok); json.dump(dict(t=t, x=4, y=y, M=M.tolist(), N=Nm.tolist()), open(out, 'w'))
else: print('none')
