#!/usr/bin/env python3
"""Export Cooper–Wallis certificates for the 22 math74 G(T(t), ...) orders (Track L6, scope
addition).  T-sequences of length t come from track C's ingredients (cw.t_matrices); the four
Williamson-type matrices are the four block classes of the first w-row block of the published
matrix (decoded PNG, already verified exact by track C).  Only the certificate matters: every
property Lean needs is re-checked here with the Lean conventions, and again in Lean."""
import json, sys
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
L6 = HERE.parent
CL = L6.parent / "classical"
sys.path.insert(0, str(CL))
import cw  # noqa
from gs_extract import dense_from_png  # noqa


def need(c, m):
    if not c:
        raise SystemExit("PRECHECK FAIL: " + m)


def circ_lean(v):
    t = len(v); i = np.arange(t)
    return np.asarray(v)[(i[:, None] - i[None, :]) % t]


def rev(t):
    R = np.zeros((t, t), dtype=np.int64)
    for i in range(t):
        R[i, (-i) % t] = 1
    return R


def gs(a, b, c, d, R):
    return np.block([[a, -(b @ R), -(c @ R), -(d @ R)], [b @ R, a, -(d.T @ R), c.T @ R],
                     [c @ R, d.T @ R, a, -(b.T @ R)], [d @ R, -(c.T @ R), b.T @ R, a]])


def tvec(t):
    X, prov = cw.t_matrices(t)
    x = [np.asarray(Xk[0], dtype=np.int64) for Xk in X]
    C = [circ_lean(v) for v in x]
    need(np.array_equal(sum(c @ c.T for c in C), t * np.eye(t, dtype=np.int64)), f"T{t}")
    R = rev(t)
    E = [gs(C[0], C[1], C[2], C[3], R), gs(C[1], -C[0], C[3], -C[2], R),
         gs(C[2], -C[3], -C[0], C[1], R), gs(C[3], C[2], -C[1], -C[0], R)]
    need(np.array_equal(sum(np.abs(e) for e in E), np.ones((4 * t, 4 * t), dtype=np.int64)), f"E{t}")
    return x, prov


rec = json.load(open(CL / "math74_recipes.json"))
ORD = [2796, 2892, 3052, 3460, 3940, 4796, 4820, 4844, 5364, 5588, 6108, 6580, 7612, 8412, 8636,
       8660, 8668, 9140, 9652, 9708, 9964, 9972]
DATA = L6 / "data"
index = json.load(open(DATA / "index.json"))
have = {n for n, *_ in index}
fails = {}
for n in (list(map(int, sys.argv[1:])) or ORD):
    r = rec[str(n)]
    t = int(r.split("T(")[1].split(")")[0]); w = n // (4 * t)
    need(4 * t * w == n, f"{n}: 4tw")
    H = dense_from_png(n).astype(np.int64)
    cls, mult = [], []
    for b in range(4 * t):
        B = H[0:w, b * w:(b + 1) * w]
        for k, C in enumerate(cls):
            if np.array_equal(B, C) or np.array_equal(B, -C):
                mult[k] += 1
                break
        else:
            cls.append(B); mult.append(1)
    # each W_k occurs t times in the first block row; a class occurring 2t times is used twice
    if any(m % t for m in mult) or sum(m // t for m in mult) != 4:
        fails[n] = f"block classes {len(cls)} with multiplicities {mult} (t = {t})"; print(n, "SKIP", fails[n]); continue
    V = [C for C, m in zip(cls, mult) for _ in range(m // t)]
    if not np.array_equal(sum(v @ v.T for v in V), 4 * w * np.eye(w, dtype=np.int64)):
        fails[n] = "sum V V^T != 4w I"; print(n, "SKIP", fails[n]); continue
    if not all(np.array_equal(V[k] @ V[l].T, V[l] @ V[k].T) for k in range(4) for l in range(k + 1, 4)):
        fails[n] = "blocks not amicable"; print(n, "SKIP", fails[n]); continue
    x, tprov = tvec(t)
    d = {"n": n, "t": t, "w": w, "T": ["".join({1: "+", -1: "-", 0: "0"}[int(v)] for v in xv) for xv in x],
         "T_source": tprov, "kind": "explicit",
         "W": ["".join("+" if v == 1 else "-" for v in Vk.ravel()) for Vk in V],
         "W_source": f"math74 PNG {n} ({r}), block classes of the first {w}-row block"}
    (DATA / f"{n}.json").write_text(json.dumps(d))
    if n not in have:
        index.append([n, t, w, "explicit"]); have.add(n)
    print(n, t, w, "exported", flush=True)
json.dump(index, open(DATA / "index.json", "w"))
json.dump(fails, open(HERE / "export_fails.json", "w"), indent=1)
print("fails", fails)
