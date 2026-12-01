"""Residue atlas: for a group/cell family, every residue r (mod 256) reachable by a rank-2 or rank-4
cyclotomic word system (sums = 1 mod 256 after a global sign). Output JSON lines."""
import sys, json, itertools
import numpy as np
from sympy import factorint
from wordsearch import cellmap, corr_batch

def family_vectors(a, b, ea, eb):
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
    masks, signs, S = masks[keep], signs[keep], S[keep]
    signs = signs * np.where(S % 256 == 1, 1, -1)[:, None]
    # dedupe identical words
    if len(signs) == 0: return cm, masks, signs, np.zeros((0, len(reps)), dtype=np.int64)
    V = []
    for i in range(0, len(signs), 1024):
        C = corr_batch(signs[i:i+1024][:, cm].astype(float))
        V.append(C[(slice(None),) + ri] % 256)
    return cm, masks, signs, np.concatenate(V)

def atlas(a, b, ea, eb, maxpairs=3_000_000):
    cm, masks, signs, V = family_vectors(a, b, ea, eb)
    n = len(V); res2, res4 = {}, {}
    if n == 0: return res2, res4
    for i in range(n):
        P = (V[i][None, :] + V[i:]) % 256
        const = np.all(P == P[:, :1], axis=1)
        for jj in np.nonzero(const)[0]:
            r = (2 - int(P[jj, 0])) % 256
            res2.setdefault(r, (i, i + jj))
    if n * (n + 1) // 2 <= maxpairs:
        table = {}
        for i in range(n):
            P = (V[i][None, :] + V[i:]) % 256
            D = (P - P[:, :1]) % 256
            for jj in range(len(P)):
                table.setdefault(D[jj].astype(np.uint8).tobytes(), {}).setdefault(int(P[jj, 0]), (i, i + jj))
        for key, lst in table.items():
            neg = ((-np.frombuffer(key, dtype=np.uint8).astype(np.int64)) % 256).astype(np.uint8).tobytes()
            if neg in table:
                for c1, (i, j) in lst.items():
                    for c2, (k, l) in table[neg].items():
                        r = (4 - (c1 + c2)) % 256
                        res4.setdefault(r, (i, j, k, l))
    return res2, res4

if __name__ == '__main__':
    a, b, ea, eb = map(int, sys.argv[1:5])
    r2, r4 = atlas(a, b, ea, eb)
    print(json.dumps({'a': a, 'b': b, 'ea': ea, 'eb': eb, 'p': a * b, 'r2': sorted(r2), 'r4': sorted(r4)}))
