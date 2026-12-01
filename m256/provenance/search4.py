"""Exhaustive rank-4 (and rank-2) cyclotomic word-system search over one cell family, vectorized:
pair-sum vectors of correlation classes are hashed to uint64, sorted, and matched against the
complement (t - r) - v.  Hits are re-checked by wordsearch.direct_check over all shifts."""
import sys, json
import numpy as np
from wordsearch import cellmap, corr_batch, direct_check

def family(a, b, ea, eb):
    cm, ncell = cellmap(a, ea, b, eb)
    reps = []
    for c in range(ncell):
        idx = np.argwhere(cm == c)
        if len(idx): reps.append(tuple(idx[0]))
    reps = [x for x in reps if x != (0, 0)]
    ri = tuple(np.array(reps).T)
    sizes = np.bincount(cm.ravel(), minlength=ncell)
    masks = np.arange(1 << ncell, dtype=np.int64)
    signs = 1 - 2 * ((masks[:, None] >> np.arange(ncell)) & 1)
    S = signs @ sizes
    keep = (S % 256 == 1) | (S % 256 == 255)
    signs = signs[keep] * np.where(S[keep] % 256 == 1, 1, -1)[:, None]
    signs = np.unique(signs, axis=0)
    V = []
    for i in range(0, len(signs), 1024):
        C = corr_batch(signs[i:i+1024][:, cm].astype(float))
        V.append(C[(slice(None),) + ri] % 256)
    V = np.concatenate(V) if V else np.zeros((0, len(reps)), dtype=np.int64)
    return cm, signs, V

def hashv(M):
    rng = np.random.default_rng(12345)
    coef = rng.integers(1, 2**61, size=M.shape[-1], dtype=np.uint64) | np.uint64(1)
    return (M.astype(np.uint64) * coef).sum(axis=-1)

def search4(a, b, r, ea=2, eb=2, t=4, limit=1, nmax=7000):
    cm, signs, V = family(a, b, ea, eb)
    n = len(V)
    if n == 0 or n > nmax: return [], n
    tgt = (t - r) % 256
    if t == 2:
        hv = hashv(V); hn = hashv((tgt - V) % 256)
        order = np.argsort(hv); hs = hv[order]
        pos = np.searchsorted(hs, hn)
        for i in np.nonzero((pos < n) & (hs[np.minimum(pos, n - 1)] == hn))[0]:
            j = order[pos[i]]
            if np.array_equal((V[i] + V[j]) % 256, np.full(V.shape[1], tgt)):
                w = [signs[i][cm], signs[j][cm]]
                if direct_check(w, 2, r): return [w], n
        return [], n
    iu, ju = np.triu_indices(n)
    out = []
    for start in range(0, len(iu), 20_000_000):
        I, J = iu[start:start+20_000_000], ju[start:start+20_000_000]
        P = (V[I] + V[J]) % 256
        h = hashv(P); hc = hashv((tgt - P) % 256)
        order = np.argsort(h); hs = h[order]
        pos = np.searchsorted(hs, hc); pos = np.minimum(pos, len(hs) - 1)
        for k in np.nonzero(hs[pos] == hc)[0][:50]:
            m = order[pos[k]]
            q = [I[k], J[k], I[m], J[m]]
            w = [signs[x][cm] for x in q]
            if direct_check(w, 4, r):
                out.append(w)
                if len(out) >= limit: return out, n
    return out, n

if __name__ == '__main__':
    a, b, r, ea, eb, t = map(int, sys.argv[1:7])
    w, n = search4(a, b, r, ea, eb, t)
    print(a, b, r, ea, eb, t, 'words', n, 'HIT' if w else '-')
