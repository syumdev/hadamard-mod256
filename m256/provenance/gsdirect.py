"""Direct mod-256 GS words: four +-1 words on Z_a x Z_b (n = 4ab), constant on cyclotomic cells,
with sum_k corr_k(u) = 0 mod 256 for all u != 0 (premise of checkGSN 256). Hits re-checked over all shifts."""
import sys, json
import numpy as np
from wordsearch import cellmap, corr_batch

def gs_direct(a, b, ea=2, eb=2, M=256, npick=3000, seed=0, limit=1):
    cm, ncell = cellmap(a, ea, b, eb)
    reps = []
    for c in range(ncell):
        idx = np.argwhere(cm == c)
        if len(idx): reps.append(tuple(idx[0]))
    reps = [x for x in reps if x != (0, 0)]
    ri = tuple(np.array(reps).T)
    rng = np.random.default_rng(seed)
    nm = 1 << ncell
    masks = np.arange(nm) if nm <= npick else rng.choice(nm, npick, replace=False)
    masks = masks[(masks & 1) == 0]  # global sign of each word is irrelevant: fix cell-0 bit
    signs = 1 - 2 * ((masks[:, None] >> np.arange(ncell)) & 1)
    V = []
    for i in range(0, len(signs), 512):
        C = corr_batch(signs[i:i+512][:, cm].astype(float))
        V.append(C[(slice(None),) + ri] % M)
    V = np.concatenate(V); m = len(V)
    table = {}
    for i in range(m):
        P = (V[i][None, :] + V[i:]) % M
        for jj, row in enumerate(P):
            table.setdefault(row.astype(np.uint16).tobytes(), (i, i + jj))
    out = []
    for key, (i, j) in table.items():
        need = ((-np.frombuffer(key, dtype=np.uint16).astype(np.int64)) % M).astype(np.uint16).tobytes()
        if need in table:
            k, l = table[need]
            words = [signs[x][cm] for x in (i, j, k, l)]
            tot = sum(corr_batch(w[None].astype(float))[0] for w in words)
            z = tot % M; z[0, 0] = 0
            if np.all(z == 0) and tot[0, 0] == 4 * a * b:
                out.append({'a': a, 'b': b, 'ea': ea, 'eb': eb, 'M': M,
                            'masks': [int(masks[x]) for x in (i, j, k, l)],
                            'words': [''.join('+' if v == 1 else '-' for v in w.ravel()) for w in words]})
                if len(out) >= limit: break
    return out

if __name__ == '__main__':
    a, b, ea, eb = map(int, sys.argv[1:5])
    r = gs_direct(a, b, ea, eb)
    print(json.dumps([{k: v for k, v in x.items() if k != 'words'} for x in r]))
