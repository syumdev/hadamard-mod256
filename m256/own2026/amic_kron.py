"""Exhaustive search of M = A (x) H + B (x) Q, N = I_m (x) H (m = k = 4 here generalised):
A: diagonal +-1, off-diagonal 0/+-2 ; B: 0/+-2, supports disjoint, per block row a off-diagonal A blocks
and b B blocks.  Checks the full t x t conditions directly.  Usage: amic_kron.py k m a b out.json"""
import numpy as np, itertools as it, sys, json
k, m, a, b, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
def mats(k, w):
    rows = [np.array(r) for r in it.product((-1, 0, 1), repeat=k) if sum(1 for v in r if v) == w]
    res = []
    def rec(ch):
        if len(ch) == k: res.append(np.array(ch)); return
        for r in rows:
            if all(r @ q == 0 for q in ch) and (len(ch) > 0 or r[np.flatnonzero(r)[0]] == 1): rec(ch + [r])
    rec([]); return res
Hs = mats(k, k); Qs = mats(k, k - 1) if k > 1 else []
# choose a few H (skew-type and Sylvester) and all Q with first nonzero of row 0 positive
Hsel = [h for h in Hs if np.array_equal(h + h.T, 2 * np.eye(k, dtype=int))][:6] + [Hs[0]]
print('H choices', len(Hsel), 'Q choices', len(Qs), flush=True)
# support patterns: for each row, off-diag positions split into a A-positions and b B-positions (symmetric patterns)
offd = [(i, j) for i in range(m) for j in range(i + 1, m)]
sols = []
y = a * k + b * (k - 1); c = k + 4 * y; t = m * k
for Asupp in it.combinations(offd, m * a // 2):
    degA = [sum(1 for e in Asupp if i in e) for i in range(m)]
    if any(d != a for d in degA): continue
    rest = [e for e in offd if e not in Asupp]
    for Bsupp in it.combinations(rest, m * b // 2):
        degB = [sum(1 for e in Bsupp if i in e) for i in range(m)]
        if any(d != b for d in degB): continue
        for H in Hsel:
            Nm = np.kron(np.eye(m, dtype=int), H)
            for Q in Qs:
                for sA in it.product((1, -1), repeat=len(Asupp)):
                    for sB in it.product((1, -1), repeat=len(Bsupp)):
                        for asym in it.product((1, -1), repeat=len(Asupp)):   # allow non-symmetric signs
                            A = np.zeros((m, m), int); B = np.zeros((m, m), int)
                            for (i, j), s1, s2 in zip(Asupp, sA, asym): A[i, j] = 2 * s1; A[j, i] = 2 * s1 * s2
                            for (i, j), s1 in zip(Bsupp, sB): B[i, j] = 2 * s1; B[j, i] = 2 * s1
                            for D in it.product((1, -1), repeat=m):
                                A2 = A + np.diag(D)
                                for bsym in (1, -1):
                                    B2 = np.triu(B) + bsym * np.triu(B, 1).T
                                    M = np.kron(A2, H) + np.kron(B2, Q)
                                    if np.array_equal(M @ M.T, c * np.eye(t, dtype=int)) and np.array_equal(M @ Nm.T, Nm @ M.T):
                                        json.dump(dict(t=t, x=k, y=y, M=M.tolist(), N=Nm.tolist()), open(out, 'w'))
                                        print('FOUND', flush=True); sys.exit(0)
print('none')
