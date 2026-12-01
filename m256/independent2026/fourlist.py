"""Generalized-birthday 4-list search: find a in L1,b in L2,c in L3,d in L4 (index arrays into
the PAF table P, values mod 256) with P[a]+P[b]+P[c]+P[d] = T (mod 256) on every column.
Hash joins use random 64-bit linear hashes; every candidate is re-checked exactly."""
import numpy as np, time

_rng = np.random.default_rng(12345)
_coef = _rng.integers(1, 2**62, size=64, dtype=np.int64) | 1

def h64(X):
    X = X.astype(np.int64) % 256
    with np.errstate(over='ignore'):
        return (X * _coef[:X.shape[1]][None, :]).sum(axis=1)

def pairs_on(P, LA, LB, K, v, cap=40_000_000):
    """(i,j) in LA x LB with (P[i]+P[j])[K] = v mod 256"""
    ka = h64(P[LA][:, K]); kb = h64((v[None, :] - P[LB][:, K]) % 256)
    order = np.argsort(ka, kind='stable'); ks = ka[order]
    lo = np.searchsorted(ks, kb, 'left'); hi = np.searchsorted(ks, kb, 'right')
    cnt = hi - lo; tot = int(cnt.sum())
    if tot > cap: return None, None
    J = np.repeat(np.arange(len(LB)), cnt)
    starts = np.repeat(lo, cnt); offs = np.arange(tot) - np.repeat(np.cumsum(cnt) - cnt, cnt)
    I = order[starts + offs]
    I, J = LA[I], LB[J]
    ok = np.all((P[I][:, K] + P[J][:, K]) % 256 == v[None, :], axis=1)
    return I[ok], J[ok]

def fourlist(P, lists, T, K, rng, tries=100, log=None, t0=None):
    t0 = t0 or time.time(); R = [j for j in range(P.shape[1]) if j not in K]
    L1, L2, L3, L4 = lists
    for it in range(tries):
        a = L1[rng.integers(len(L1))]; b = L2[rng.integers(len(L2))]
        v = (P[a, K] + P[b, K]) % 256
        I1, J1 = pairs_on(P, L1, L2, K, v)
        I2, J2 = pairs_on(P, L3, L4, K, (T[K] - v) % 256)
        if I1 is None or I2 is None:
            if log: log(f'it={it} too many pairs'); continue
        k1 = h64((P[I1][:, R] + P[J1][:, R]) % 256)
        k2 = h64((T[R][None, :] - P[I2][:, R] - P[J2][:, R]) % 256)
        common, i1, i2 = np.intersect1d(k1, k2, return_indices=True)
        if log: log(f'it={it} pairs={len(I1)},{len(I2)} hits={len(common)} {time.time()-t0:.0f}s')
        for x, y in zip(i1, i2):
            q = (I1[x], J1[x], I2[y], J2[y])
            if np.all((P[q[0]] + P[q[1]] + P[q[2]] + P[q[3]]) % 256 == T % 256):
                return [int(z) for z in q], it
    return None, tries

def hist2(X):
    H = np.zeros((256, 256)); np.add.at(H, (X[:, 0] % 256, X[:, 1] % 256), 1); return H

def cconv(A, B):
    return np.rint(np.real(np.fft.ifft2(np.fft.fft2(A) * np.fft.fft2(B)))).clip(min=0)

def fourlist_hist(P, lists, T, K, rng, tries=100, log=None, t0=None, cap=20_000_000, want=1):
    """like fourlist, but the K (=2) split values v are drawn with probability proportional to
    #pairs(L1xL2 with sum v) * #pairs(L3xL4 with sum T-v): no wasted draws on unreachable v."""
    assert len(K) == 2
    t0 = t0 or time.time(); R = [j for j in range(P.shape[1]) if j not in K]
    L1, L2, L3, L4 = lists
    C12 = cconv(hist2(P[L1][:, K]), hist2(P[L2][:, K]))
    C34 = cconv(hist2(P[L3][:, K]), hist2(P[L4][:, K]))
    idx = (T[K][:, None, None] - np.indices((256, 256))) % 256
    C34r = C34[idx[0], idx[1]]
    score = C12 * C34r
    score = np.where((C12 <= cap) & (C34r <= cap), score, 0)
    tot = score.sum()
    if log: log(f'reachable split values: {(score>0).sum()} total pair-products {tot:.3g}')
    if tot == 0: return None, 0
    flat = score.ravel() / tot
    found = []
    for it in range(tries):
        k = rng.choice(len(flat), p=flat); v = np.array(divmod(k, 256))
        I1, J1 = pairs_on(P, L1, L2, K, v, cap=cap)
        I2, J2 = pairs_on(P, L3, L4, K, (T[K] - v) % 256, cap=cap)
        k1 = h64((P[I1][:, R] + P[J1][:, R]) % 256)
        k2 = h64((T[R][None, :] - P[I2][:, R] - P[J2][:, R]) % 256)
        common, i1, i2 = np.intersect1d(k1, k2, return_indices=True)
        if log: log(f'it={it} v={v.tolist()} pairs={len(I1)},{len(I2)} hits={len(common)} {time.time()-t0:.0f}s')
        for x, y in zip(i1, i2):
            q = (I1[x], J1[x], I2[y], J2[y])
            if np.all((P[q[0]].astype(np.int64) + P[q[1]] + P[q[2]] + P[q[3]]) % 256 == T % 256):
                if want == 1: return [int(z) for z in q], it
                found.append([int(z) for z in q])
                if len(found) >= want: return found, it
    return (found or None) if want > 1 else None, tries
