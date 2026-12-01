"""Williamson W(m) orders: the math74 matrix is a Williamson array of four circulant blocks.
Extract the first rows of the blocks of block-row 0 and verify (own integer code) that the
combined periodic autocorrelation is 4m at shift 0 and 0 elsewhere. Writes words/<n>.json."""
import json, sys, numpy as np
from pathlib import Path
sys.path.insert(0, '../classical')
from gs_extract import dense_from_png
out = Path('words'); out.mkdir(exist_ok=True)
for n in [92, 116, 156, 172]:
    H = dense_from_png(n).astype(np.int64); m = n // 4
    i = np.arange(m)
    words = []
    for q in range(4):
        X = H[:m, q*m:(q+1)*m]
        f = X[0]
        if not np.array_equal(X, f[(i[None, :] - i[:, None]) % m]):
            sys.exit(f"{n}: block {q} not circulant")
        words.append(f)
    paf = [sum(int(np.dot(w, np.roll(w, -s))) for w in words) for s in range(m)]
    ok = paf[0] == 4*m and all(v == 0 for v in paf[1:])
    print(n, 'PAF zero' if ok else 'PAF FAIL', paf[:5])
    if ok:
        json.dump({"order": n, "group": [m], "source": "first rows of the four circulant blocks of the math74 Williamson-array PNG",
                   "words": ["".join('+' if v > 0 else '-' for v in w) for w in words],
                   "paf_check": "combined PAF = 4m at 0, 0 elsewhere (williamson.py)"},
                  open(out/f"{n}.json", "w"), indent=1)
