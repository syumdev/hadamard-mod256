"""B(n,1) orders: math74 matrix = 4-row border + GS array of four length-m words (m = (n-4)/4).
Extract the words from the lower-right 4m x 4m GS part (diagonal block circulant, off-diagonal
blocks = +-X R with R a reversal), then verify with own integer code that the combined periodic
autocorrelation is -4 at every nonzero shift and the word sums are (+-2, 0, 0, 0). Words are
reordered/negated so the sums are (2, 0, 0, 0). Writes words/<n>.json (kind 'bordered')."""
import json, sys, numpy as np
from pathlib import Path
sys.path.insert(0, '../classical')
from gs_extract import dense_from_png
out = Path('words'); out.mkdir(exist_ok=True)
def circ_row(X):
    m = len(X); i = np.arange(m)
    return X[0] if np.array_equal(X, X[0][(i[None, :] - i[:, None]) % m]) else None
ORD = [int(a) for a in sys.argv[1:]] or [668, 716, 1676, 1772, 2092, 2292]
for n in ORD:
    H = dense_from_png(n).astype(np.int64); m = (n - 4) // 4; S = H[4:, 4:]
    j = np.arange(m)
    words = [circ_row(S[:m, :m])]
    for q in (1, 2, 3):
        blk = S[:m, q*m:(q+1)*m]
        w = None
        for perm in (j[::-1], (-j) % m):
            w = circ_row(blk[:, perm])
            if w is not None: break
        words.append(w)
    if any(w is None for w in words):
        print(n, 'layout not recognised'); continue
    paf = [sum(int(np.dot(w, np.roll(w, -u))) for w in words) for u in range(m)]
    sums = [int(w.sum()) for w in words]
    ok = paf[0] == 4*m and all(v == -4 for v in paf[1:])
    if not ok or sorted(abs(x) for x in sums) != [0, 0, 0, 2]:
        print(n, 'FAIL', paf[:4], sums); continue
    k = [abs(x) for x in sums].index(2)
    words = [words[k]] + [w for i, w in enumerate(words) if i != k]
    if words[0].sum() < 0: words[0] = -words[0]
    json.dump({"order": n, "kind": "bordered", "group": [m],
               "source": "lower-right GS part of the math74 B(n,1) PNG (border ignored; Lean uses its own border)",
               "words": ["".join('+' if v > 0 else '-' for v in w) for w in words],
               "paf_check": "combined PAF = 4m at 0, -4 elsewhere; sums (2,0,0,0) (bordered.py)"},
              open(out/f"{n}.json", "w"), indent=1)
    print(n, 'OK m =', m, 'sums', [int(w.sum()) for w in words])
