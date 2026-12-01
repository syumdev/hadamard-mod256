import numpy as np, itertools as it, sys, json
m, a, b, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
S = np.array([[0, 1, 1, 1], [-1, 0, 1, -1], [-1, -1, 0, 1], [-1, 1, -1, 0]]); H = np.eye(4, dtype=int) + S
def mats(k, w):
    rows = [np.array(r) for r in it.product((-1, 0, 1), repeat=k) if sum(1 for v in r if v) == w]
    res = []
    def rec(ch):
        if len(ch) == k: res.append(np.array(ch)); return
        for r in rows:
            if all(r @ q == 0 for q in ch): rec(ch + [r])
    rec([]); return res
W43 = mats(4, 3); Had = mats(4, 4)
y = 4 * a + 3 * b; c = 4 + 4 * y; t = 4 * m; Nm = np.kron(np.eye(m, dtype=int), H)
# diagonal blocks: Hadamard D with D H^T symmetric (needed for amicability of the diagonal block pair)
Dg = [D for D in Had if np.array_equal(D @ H.T, (D @ H.T).T)]
Ab = [2 * U for U in Had]
Bb = [2 * U for U in W43]
print('diag', len(Dg), 'A', len(Ab), 'B', len(Bb), flush=True)
rng = np.random.default_rng(int(sys.argv[5]) if len(sys.argv) > 5 else 0)
def cands_row(i, prev, cap=20000):
    others = [j for j in range(m) if j != i]; L = []
    for Acols in it.combinations(others, a):
        Bcols = [j for j in others if j not in Acols][:b]
        if len(Bcols) < b: continue
        # enumerate with pruning: build block-row Gram contributions
        for D in Dg:
            for Achoice in it.product(range(len(Ab)), repeat=a):
                G = D @ D.T + sum(Ab[q] @ Ab[q].T for q in Achoice)
                need = c * np.eye(4, dtype=int) - G
                for Bi in range(len(Bb)):
                    if not np.array_equal(Bb[Bi] @ Bb[Bi].T, need): continue
                    blocks = {i: D}
                    for j, q in zip(Acols, Achoice): blocks[j] = Ab[q]
                    blocks[Bcols[0]] = Bb[Bi]
                    for j in range(m): blocks.setdefault(j, np.zeros((4, 4), int))
                    R = np.hstack([blocks[j] for j in range(m)])
                    if not np.array_equal(R @ R.T, c * np.eye(4, dtype=int)): continue
                    Ni = Nm[4 * i:4 * i + 4]; ok = True
                    for jj, P in prev:
                        Nj = Nm[4 * jj:4 * jj + 4]
                        if np.any(R @ P.T) or not np.array_equal(R @ Nj.T, Ni @ P.T): ok = False; break
                    if ok:
                        L.append(R)
                        if len(L) >= cap: return L
    return L
def rec(i, prev):
    if i == m: return prev
    L = cands_row(i, prev, cap=200 if i else 20000)
    if i == 0: print('row0 cands', len(L), flush=True)
    idx = rng.permutation(len(L))
    for q in idx[:60]:
        r = rec(i + 1, prev + [(i, L[q])])
        if r: return r
    return None
sol = rec(0, [])
if sol:
    M = np.vstack([R for _, R in sol])
    ok = np.array_equal(M @ M.T, c * np.eye(t, dtype=int)) and np.array_equal(M @ Nm.T, Nm @ M.T)
    print('FOUND', ok); json.dump(dict(t=t, x=4, y=y, M=M.tolist(), N=Nm.tolist()), open(out, 'w'))
else: print('none')
