"""Hadamard equivalence by backtracking: find row perm/signs and column perm/signs with
diag(e) B[pi][:, sigma] diag(d) = A."""
import numpy as np
def _norm_sig(cols):
    # cols: list of tuples; normalise sign so first entry positive
    out = []
    for c in cols:
        c = tuple(c)
        if c and c[0] < 0: c = tuple(-x for x in c)
        out.append(c)
    return sorted(out)
def equivalence(A, B):
    t = len(A); A = np.asarray(A); B = np.asarray(B)
    def rec(pi, eps):
        a = len(pi)
        if a == t: return pi, eps
        for r in range(t):
            if r in pi: continue
            for e in (1, -1) if a else (1,):
                pi2, eps2 = pi + [r], eps + [e]
                SA = _norm_sig([A[:a + 1, j] for j in range(t)])
                SB = _norm_sig([np.array(eps2) * B[pi2, j] for j in range(t)])
                if SA == SB:
                    res = rec(pi2, eps2)
                    if res: return res
        return None
    res = rec([], [])
    if res is None: return None
    pi, eps = res
    Bp = np.array(eps)[:, None] * B[pi]
    sigma, d = [], []
    used = set()
    for j in range(t):
        for k in range(t):
            if k in used: continue
            if np.array_equal(Bp[:, k], A[:, j]): sigma.append(k); d.append(1); used.add(k); break
            if np.array_equal(-Bp[:, k], A[:, j]): sigma.append(k); d.append(-1); used.add(k); break
    X = Bp[:, sigma] * np.array(d)[None, :]
    assert np.array_equal(X, A)
    return pi, eps, sigma, d
if __name__ == '__main__':
    from build_dyadic import skew
    from paley49 import paley2_49
    C, H = paley2_49()
    I = [9, 46, 1, 6, 31, 2, 37, 0]; J = [5, 38, 33, 41, 11, 30, 24, 42]
    R = [x for i in I for x in (i, 50 + i)]; S = [x for j in J for x in (j, 50 + j)]
    B16 = H[np.ix_(R, S)]
    assert np.array_equal(B16 @ B16.T, 16 * np.eye(16, dtype=np.int64))
    import time; t0 = time.time()
    r = equivalence(skew(16), B16)
    print('equivalent' if r else 'NOT equivalent', time.time() - t0)
