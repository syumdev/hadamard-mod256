"""Coefficient search for the complex (Round-11 type) inflation of order 2284 = 2*(374 + 12*64):
t = 12 Gaussian coefficient matrices M = R + iQ, N = iP with R, Q, P real symmetric,
  P: zero diagonal, weight 8 per row, P^2 = 8I
  Q = I + Phi, Phi symmetric weight 2 per row (the F positions),  QP = -PQ
  R = -Z + Psi (Psi on P- and F-positions, +-1), R^2 + Q^2 = 14I, QR = RQ, RP = PR.
Then (M (x) I + N (x) D) has Gram 14 + 13*8 = 118 (mod 128) on sum-zero vectors.
Stage A: symmetric W(6,4) B with zero diagonal (exhaustive), P = B (x) H2 (and permutations).
Stage B: split the complement of supp(P) into a 2-factor (F) and a perfect matching (zeros); Phi signs by
exhaustion.  Writes candidates to stageB.json."""
import itertools, json, numpy as np
H2 = np.array([[1, 1], [1, -1]])
def symW64():
    out = []
    # rows: zero diag, weight 4; choose zero-pattern matching sigma (one off-diag zero per row, symmetric)
    pairs = list(itertools.combinations(range(6), 2))
    for sigma_pairs in [((0, 1), (2, 3), (4, 5))]:  # wlog up to relabelling
        Z = np.eye(6, dtype=int)
        for a, b in sigma_pairs: Z[a, b] = Z[b, a] = 1
        edges = [(i, j) for i in range(6) for j in range(i + 1, 6) if not Z[i, j]]
        for bits in range(1 << len(edges)):
            B = np.zeros((6, 6), dtype=int)
            for k, (i, j) in enumerate(edges):
                v = -1 if (bits >> k) & 1 else 1; B[i, j] = B[j, i] = v
            if np.array_equal(B @ B, 4 * np.eye(6, dtype=int)): out.append(B)
    return out
Bs = symW64(); print('symmetric W(6,4):', len(Bs))
cands = []
for B in Bs[:64]:
    P = np.kron(B, H2)
    assert np.array_equal(P @ P, 8 * np.eye(12, dtype=int)) and np.array_equal(P, P.T)
    comp = [(i, j) for i in range(12) for j in range(i + 1, 12) if P[i, j] == 0]
    # choose perfect matching of zeros inside comp; rest must be 2-regular
    deg = lambda E: np.bincount(np.array(E).ravel(), minlength=12)
    for Mt in itertools.combinations(comp, 6):
        if not np.all(deg(list(Mt)) == 1): continue
        F = [e for e in comp if e not in Mt]
        if not np.all(deg(F) == 2): continue
        for bits in range(1 << len(F)):
            Phi = np.zeros((12, 12), dtype=int)
            for k, (i, j) in enumerate(F):
                v = -1 if (bits >> k) & 1 else 1; Phi[i, j] = Phi[j, i] = v
            Q = np.eye(12, dtype=int) + Phi
            if np.array_equal(Q @ P, -(P @ Q)):
                cands.append(dict(P=P.tolist(), Phi=Phi.tolist(), zeros=[list(e) for e in Mt]))
    if len(cands) > 2000: break
print('stage B candidates:', len(cands))
json.dump(cands, open('stageB.json', 'w'))
