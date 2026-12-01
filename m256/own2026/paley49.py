"""Paley II Hadamard matrix of order 100 over F_49 and a search for an 8x8 Hadamard submatrix of its
conference core (giving a Sylvester-class 16x16 corner C[I,J] (x) [[1,1],[1,-1]])."""
import numpy as np, itertools as it, sys
from fields import field
def paley2_49():
    q = 49; add, mul, g = field(q)
    sq = {int(mul[x, x]) for x in range(1, q)}
    neg = np.array([int(np.flatnonzero(add[x] == 0)[0]) for x in range(q)])
    chi = np.array([0] + [1 if x in sq else -1 for x in range(1, q)])
    Q = np.array([[chi[add[y, neg[x]]] for y in range(q)] for x in range(q)])
    C = np.ones((q + 1, q + 1), dtype=np.int64); C[0, 0] = 0; C[1:, 1:] = Q
    assert np.array_equal(C @ C.T, q * np.eye(q + 1, dtype=np.int64)) and np.array_equal(C, C.T)
    I = np.eye(q + 1, dtype=np.int64)
    H = np.block([[C + I, C - I], [C - I, -C - I]])
    assert np.array_equal(H @ H.T, 100 * np.eye(100, dtype=np.int64))
    return C, H
def find_h8(C, tries=200000, rng=np.random.default_rng(5)):
    n = len(C)
    for tr in range(tries):
        I = rng.choice(n, 8, replace=False)
        cols = [j for j in range(n) if j not in set(I.tolist())]
        V = C[np.ix_(I, cols)]                       # 8 x 42, entries +-1
        V = V * V[0][None, :]                        # normalise columns by first row
        uniq, idx = np.unique(V.T, axis=0, return_index=True)
        G = (uniq @ uniq.T) == 0
        m = len(uniq)
        # clique of size 8 in orthogonality graph
        def ext(cl, cand):
            if len(cl) == 8: return cl
            for a in cand:
                if len(cl) + len([b for b in cand if b > a]) < 7: break
                r = ext(cl + [a], [b for b in cand if b > a and G[a, b]])
                if r: return r
            return None
        cl = ext([], list(range(m)))
        if cl:
            J = [cols[idx[c]] for c in cl]
            return list(map(int, I)), J
    return None
if __name__ == '__main__':
    C, H = paley2_49()
    r = find_h8(C)
    print(r)
    if r:
        I, J = r; S = C[np.ix_(I, J)]; print(S @ S.T)
