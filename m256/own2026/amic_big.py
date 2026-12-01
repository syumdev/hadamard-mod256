"""t x t amicable pair with N fixed = block-diagonal of H2's (x=2) or H4's (x=4); M: +-1 on N's support,
+-2 on y positions, 0 on the remaining y0 positions of each row.  Conditions: M M^T = (x+4y) I,
M N^T = N M^T (N N^T = x I by construction).  Randomised DFS over rows."""
import numpy as np, itertools as it, sys, json, time
t, x, y = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
rng = np.random.default_rng(seed); y0 = t - x - y
Hx = np.array([[1, 1], [1, -1]]) if x == 2 else np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]])
N = np.kron(np.eye(t // x, dtype=int), Hx)
def row_cands(i):
    blk = i // x; Xpos = list(range(blk * x, blk * x + x)); rest = [c for c in range(t) if c not in Xpos]
    out = []
    for Z in it.combinations(rest, y0):
        Y = [c for c in rest if c not in Z]
        for sx in it.product((1, -1), repeat=x):
            m = np.zeros(t, int); m[Xpos] = sx
            out.append((m, Y))
    return out
# expand Y2 signs lazily: candidate = (base m with X signs, Y positions); full rows enumerated with numpy
cands = []
for i in range(t):
    rows = []
    for m, Y in row_cands(i):
        S = np.array(list(it.product((1, -1), repeat=len(Y))))
        Mrows = np.repeat(m[None, :], len(S), axis=0); Mrows[:, Y] = 2 * S
        rows.append(Mrows)
    cands.append(np.vstack(rows))
    print('row', i, 'cands', len(cands[-1]), flush=True)
    if i >= x: break   # rows in the same block position share structure; reuse by permutation below
# rows of different blocks: candidate sets are column permutations of the first block's sets
base = [cands[j] for j in range(x)]
def cands_for(i):
    blk = i // x; j = i % x
    perm = np.arange(t)
    perm[0:x], perm[blk * x: blk * x + x] = np.arange(blk * x, blk * x + x), np.arange(0, x)
    return base[j][:, perm]
C = [cands_for(i) for i in range(t)]
order = list(range(t))
sol = None; t0 = time.time()
def rec(k, chosen):
    global sol
    if k == t: sol = chosen; return True
    i = order[k]; Ci = C[i]
    mask = np.ones(len(Ci), bool)
    for (j, mj) in chosen:
        nj = N[j]; ni = N[i]
        mask &= (Ci @ mj == 0) & (Ci @ nj == (mj @ ni))
    idx = np.flatnonzero(mask)
    if len(idx) == 0: return False
    rng.shuffle(idx)
    for q in idx[:BR]:
        if rec(k + 1, chosen + [(i, Ci[q])]): return True
        if time.time() - t0 > TL: return False
    return False
BR = int(sys.argv[5]) if len(sys.argv) > 5 else 30; TL = float(sys.argv[6]) if len(sys.argv) > 6 else 600
best = 0
for restart in range(100000):
    order = list(rng.permutation(t))
    if rec(0, []) or time.time() - t0 > TL: break
if sol:
    M = np.zeros((t, t), int)
    for i, m in sol: M[i] = m
    G = M @ M.T; A = M @ N.T
    print('M\n', M); print('MMt ok', np.array_equal(G, (x + 4 * y) * np.eye(t, dtype=int)), 'amicable', np.array_equal(A, A.T))
    json.dump(dict(t=t, x=x, y=y, M=M.tolist(), N=N.tolist()), open(f'amicable_t{t}_x{x}_y{y}.json', 'w'))
else: print('none', time.time() - t0)
