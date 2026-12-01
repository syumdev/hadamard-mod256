"""4-list (Wagner-style) search: find words A,B,C,D (rows of a PAF table) with
PAF_A+PAF_B+PAF_C+PAF_D = T (mod 256) on every shift class."""
import numpy as np, collections

def encode(X, mods=256):
    # X: (N,k) ints mod 256 -> int64 key
    k = np.zeros(len(X), dtype=np.int64)
    for j in range(X.shape[1]): k = k * 256 + (X[:, j] % 256)
    return k

def pairs_with(U, K, v):
    """all (i,j) i<=j with (U[i]+U[j])[K] = v mod 256"""
    key = encode(U[:, K]); need = encode((v[None, :] - U[:, K]) % 256)
    order = np.argsort(key, kind='stable'); ks = key[order]
    lo = np.searchsorted(ks, need, 'left'); hi = np.searchsorted(ks, need, 'right')
    cnt = hi - lo
    I = np.repeat(np.arange(len(U)), cnt)
    starts = np.repeat(lo, cnt); offs = np.arange(cnt.sum()) - np.repeat(np.cumsum(cnt) - cnt, cnt)
    J = order[starts + offs]
    m = I <= J
    return I[m], J[m]

def wagner(U, T, K, rng, tries=200, want=1):
    R = [j for j in range(U.shape[1]) if j not in K]
    out = []
    for it in range(tries):
        a = rng.integers(len(U)); b = rng.integers(len(U))
        v = (U[a, K] + U[b, K]) % 256           # guaranteed achievable
        I1, J1 = pairs_with(U, K, v)
        I2, J2 = pairs_with(U, K, (T[K] - v) % 256)
        if len(I1) == 0 or len(I2) == 0: continue
        k1 = encode((U[I1][:, R] + U[J1][:, R]) % 256)
        k2 = encode((T[R][None, :] - U[I2][:, R] - U[J2][:, R]) % 256)
        common, i1, i2 = np.intersect1d(k1, k2, return_indices=True)
        if len(common):
            for x, y in zip(i1, i2):
                out.append((int(I1[x]), int(J1[x]), int(I2[y]), int(J2[y])))
            if len(out) >= want: return out, it
    return out, tries
