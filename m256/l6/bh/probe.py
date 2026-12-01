#!/usr/bin/env python3
"""For the 22 math74 orders G(T(t), ...): decode the published matrix H (order n = 4tw) and test
whether its first w-row block consists of 4t blocks of size w x w falling into exactly four
classes {±V_0,..,±V_3}; then check whether V can serve as the Williamson-type input of the
Cooper–Wallis theorem (±1, pairwise amicable V_k V_l^T = V_l V_k^T, sum V V^T = 4w I).
Also tries both Kronecker layouts (E⊗W: blocks of size w; W⊗E: strided)."""
import json, sys, itertools
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
CL = HERE.parent.parent / "classical"
sys.path.insert(0, str(CL))
from gs_extract import dense_from_png  # noqa
rec = json.load(open(CL / "math74_recipes.json"))
ORD = [2796, 2892, 3052, 3460, 3940, 4796, 4820, 4844, 5364, 5588, 6108, 6580, 7612, 8412, 8636,
       8660, 8668, 9140, 9652, 9708, 9964, 9972]
out = {}
for n in (map(int, sys.argv[1:]) if len(sys.argv) > 1 else ORD):
    r = rec[str(n)]
    t = int(r.split("T(")[1].split(")")[0])
    w = n // (4 * t)
    H = dense_from_png(n).astype(np.int64)
    ok_exact = None  # already verified exactly by track C (mhcheck, two engines)
    res = {"recipe": r, "t": t, "w": w, "H_exact_checked_by": "track C"}
    for layout in ("E(x)W", "W(x)E"):
        if layout == "E(x)W":
            blocks = [H[0:w, b * w:(b + 1) * w] for b in range(4 * t)]
            rowblocks = lambda a: [H[a * w:(a + 1) * w, b * w:(b + 1) * w] for b in range(4 * t)]
        else:
            g = 4 * t
            Hs = H.reshape(w, g, w, g).transpose(1, 0, 3, 2).reshape(n, n)  # regroup indices x*g+a -> a*w+x
            blocks = [Hs[0:w, b * w:(b + 1) * w] for b in range(4 * t)]
            rowblocks = lambda a, Hs=Hs: [Hs[a * w:(a + 1) * w, b * w:(b + 1) * w] for b in range(4 * t)]
        classes = []
        for B in blocks:
            if not any(np.array_equal(B, C) or np.array_equal(B, -C) for C in classes):
                classes.append(B)
        # classes across all block rows
        allc = []
        for a in range(4 * t):
            for B in rowblocks(a):
                if not any(np.array_equal(B, C) or np.array_equal(B, -C) for C in allc):
                    allc.append(B)
                if len(allc) > 64:
                    break
            if len(allc) > 64:
                break
        info = {"row0_classes": len(classes), "all_classes": len(allc)}
        if len(classes) == 4:
            V = classes
            info["sum4w"] = bool(np.array_equal(sum(v @ v.T for v in V), 4 * w * np.eye(w, dtype=np.int64)))
            info["amicable"] = [bool(np.array_equal(V[k] @ V[l].T, V[l] @ V[k].T))
                                for k in range(4) for l in range(k + 1, 4)]
            info["commute"] = [bool(np.array_equal(V[k] @ V[l], V[l] @ V[k])) for k in range(4) for l in range(k + 1, 4)]
            info["symmetric"] = [bool(np.array_equal(v, v.T)) for v in V]
        res[layout] = info
    out[n] = res
    print(n, json.dumps(res), flush=True)
json.dump(out, open(HERE / "probe.json", "w"), indent=1)
