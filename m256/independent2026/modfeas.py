"""Exact feasibility of the 4-list target modulo 2^j (j=3..8) on reduced PAF tables:
reachable sets of pair sums are computed on distinct reduced vectors, so the answer is exact."""
import numpy as np
def reach(P, lists, T, mod):
    R = [np.unique(P[l] % mod, axis=0) for l in lists]
    def psum(A, B):
        S = (A[:, None, :] + B[None, :, :]).reshape(-1, A.shape[1]) % mod
        return np.unique(S, axis=0)
    if len(R[0]) * len(R[1]) > 3e7 or len(R[2]) * len(R[3]) > 3e7: return None, [len(r) for r in R]
    A = psum(R[0], R[1]); B = psum(R[2], R[3])
    need = (T[None, :] - B) % mod
    a = {x.tobytes() for x in A.astype(np.int64)}
    hit = sum(1 for x in need.astype(np.int64) if x.tobytes() in a)
    return hit, [len(r) for r in R]
