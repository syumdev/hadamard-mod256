"""Search T-matrices of prime order t modulo M: four circulant {0,+-1} matrices with supports
partitioning Z_t and sum_k PAF_k(u) = 0 (mod M) for u != 0.  Each T_k is invariant under the
multiplier subgroup of order h of Z_t^*; cells = {0} and the cosets.  Hits are re-checked directly."""
import itertools, json, sys
import numpy as np
from sympy import primitive_root

def cells(t, h):
    g = primitive_root(t); e = (t - 1) // h
    c = np.zeros(t, dtype=np.int64); x = 1
    for k in range(t - 1):
        c[x] = 1 + (k % e); x = x * g % t
    return c, e + 1

def paf_total(T):
    F = np.fft.fft(T, axis=-1)
    return np.rint(np.real(np.fft.ifft(np.abs(F) ** 2, axis=-1))).astype(np.int64).sum(axis=-2)

def check(T, M):
    T = np.array(T)
    assert np.all((np.abs(T) == 1).sum(axis=0) == 1)
    tot = paf_total(T.astype(float)[None])[0]
    return tot[0] == T.shape[1] and np.all(tot[1:] % M == 0)

def search(t, h, M=64, limit=5, nsample=2_000_000, seed=0):
    c, nc = cells(t, h)
    rng = np.random.default_rng(seed)
    total = 8 ** nc
    hits = []
    batch = 4096
    done = 0
    if total <= nsample:
        it = (np.array(np.unravel_index(np.arange(i, min(i + batch, total)), [8] * nc)).T for i in range(0, total, batch))
    else:
        it = (rng.integers(0, 8, size=(batch, nc)) for _ in range(nsample // batch))
    for A in it:
        k = A // 2; sg = 1 - 2 * (A % 2)
        T = np.zeros((len(A), 4, t))
        for kk in range(4):
            T[:, kk, :] = np.where(k[:, c] == kk, sg[:, c], 0)
        tot = paf_total(T)
        ok = np.all(tot[:, 1:] % M == 0, axis=1)
        for i in np.nonzero(ok)[0]:
            Ti = T[i].astype(int)
            if check(Ti, M):
                hits.append(Ti.tolist())
                if len(hits) >= limit: return hits
    return hits

if __name__ == '__main__':
    t, h, M = map(int, sys.argv[1:4])
    hs = search(t, h, M)
    print(t, h, M, len(hs))
    if hs: json.dump(hs, open(f'tmod_{t}_{h}_{M}.json', 'w'))
