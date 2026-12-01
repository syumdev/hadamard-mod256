#!/usr/bin/env python3
"""Export compact Cooper-Wallis certificates for the remaining large classical orders (Track L6).

For each order n (method 'cooper-wallis' in m256/classical/results_cw.jsonl, still listed in
lean/data/remaining_by_family.json): t, w, four T-vectors of length t (entries -1/0/1), and
either a Turyn e-sequence (length 2w, Paley conference matrix on PG(1,q)) or four explicit
w x w Williamson-type matrices.  The data come from track C's ingredient code (cw.py); every
property Lean needs is re-checked here with the SAME conventions as the Lean definitions,
and again inside Lean.
"""
import json, sys
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
CL = HERE.parent / "classical"
sys.path.insert(0, str(CL))
import cw  # noqa: E402

rem = json.load(open(HERE.parent.parent / "lean/data/remaining_by_family.json"))
rem = set(rem["families"]["classical existence (non-Paley, no GS words yet)"])
recs = {}
for l in open(CL / "results_cw.jsonl"):
    r = json.loads(l)
    recs[int(r["order"])] = r
orders = sorted(n for n in rem if recs.get(n, {}).get("method") == "cw"
                and recs[n]["recipe"].get("method") == "cooper-wallis")
print(len(orders), "orders")


def need(c, m):
    if not c:
        raise SystemExit("PRECHECK FAIL: " + m)


def circ_lean(v):  # Mathlib: circulant v i j = v (i - j)
    t = len(v)
    i = np.arange(t)
    return np.asarray(v)[(i[:, None] - i[None, :]) % t]


def rev(t):
    R = np.zeros((t, t), dtype=np.int64)
    for i in range(t):
        R[i, (-i) % t] = 1
    return R


def gs(a, b, c, d, R):  # Hadamard128.gsBlocks
    return np.block([[a, -(b @ R), -(c @ R), -(d @ R)],
                     [b @ R, a, -(d.T @ R), c.T @ R],
                     [c @ R, d.T @ R, a, -(b.T @ R)],
                     [d @ R, -(c.T @ R), b.T @ R, a]])


def E_mats(x):
    t = len(x[0])
    C = [circ_lean(v) for v in x]
    R = rev(t)
    return [gs(C[0], C[1], C[2], C[3], R), gs(C[1], -C[0], C[3], -C[2], R),
            gs(C[2], -C[3], -C[0], C[1], R), gs(C[3], C[2], -C[1], -C[0], R)]


tcache = {}


def tvec(t):
    if t not in tcache:
        X, prov = cw.t_matrices(t)
        x = [np.asarray(Xk[0], dtype=np.int64) for Xk in X]  # cw.circ row 0 = the vector
        # Lean-convention checks
        need(all(np.isin(v, [-1, 0, 1]).all() for v in x), f"T{t} alphabet")
        need(np.array_equal(sum(np.abs(v) for v in x), np.ones(t, dtype=np.int64)), f"T{t} partition")
        C = [circ_lean(v) for v in x]
        need(np.array_equal(sum(c @ c.T for c in C), t * np.eye(t, dtype=np.int64)), f"T{t} sum")
        E = E_mats(x)
        A = np.stack([np.abs(e) for e in E])
        need(np.array_equal(A.sum(0), np.ones((4 * t, 4 * t), dtype=np.int64)), f"E{t} one-hot")
        for k in range(4):
            need(np.array_equal(E[k] @ E[k].T, t * np.eye(4 * t, dtype=np.int64)), f"E{t}_{k} gram")
            for l in range(k + 1, 4):
                need(not (E[k] @ E[l].T + E[l] @ E[k].T).any(), f"E{t} cross {k}{l}")
        tcache[t] = (x, prov)
    return tcache[t]


def turyn_checks(e, w):
    m = 2 * w
    N = 2 * m
    e = np.asarray(e, dtype=np.int64)
    need(len(e) == m and e[0] == 0 and np.all(np.abs(e[1:]) == 1), "e shape/alphabet")
    et = lambda d: e[d % N] if d % N < m else -e[d % N - m]
    sg = lambda i: 1 if i % 2 == 0 else -1
    C = np.array([[sg(i) * et(j - i) for j in range(m)] for i in range(m)])
    need(np.array_equal(C, C.T), "C symmetric")
    need(np.all(np.diag(C) == 0) and np.all(np.abs(C + np.eye(m, dtype=np.int64)) >= 1), "C entries")
    need(all(et(x + m) == -et(x) for x in range(N)), "negacyclic")
    etv = np.array([et(d) for d in range(N)])
    for u in range(N):
        s = int(sum(etv[k] * etv[(k + u) % N] for k in range(m)))
        want = m - 1 if u == 0 else (-(m - 1) if u == m else 0)
        need(s == want, f"N({u}) = {s} != {want}")
    lo, hi = C[:w, :w], C[w:, w:]
    need(np.array_equal(hi, -lo) and np.array_equal(C[w:, :w], C[:w, w:]), "block form")
    need(np.array_equal(C @ C.T, (m - 1) * np.eye(m, dtype=np.int64)), "C C^T")


out = []
for n in orders:
    rec = recs[n]["recipe"]
    t, w = int(rec["t"]), int(rec["w"])
    need(4 * t * w == n, f"{n}: 4tw")
    x, tprov = tvec(t)
    wt = rec["WT"]
    d = {"n": n, "t": t, "w": w, "T": ["".join({1: "+", -1: "-", 0: "0"}[int(v)] for v in xv) for xv in x],
         "T_source": tprov}
    if wt["source"].startswith("turyn"):
        turyn_checks(wt["e"], w)
        d.update(kind="turyn", e="".join({1: "+", -1: "-", 0: "0"}[v] for v in wt["e"]), q=wt["q"],
                 W_source=wt["source"])
    else:
        src = "kumar" if wt["source"].startswith("Kumar") else "sage"
        W, info = cw.wt(w, src)
        Wn = [np.asarray(Wk, dtype=np.int64) for Wk in W]
        need(np.array_equal(sum(a @ a.T for a in Wn), 4 * w * np.eye(w, dtype=np.int64)), f"{n}: W sum")
        for k in range(4):
            for l in range(k + 1, 4):
                need(np.array_equal(Wn[k] @ Wn[l].T, Wn[l] @ Wn[k].T), f"{n}: W amicable {k}{l}")
        d.update(kind="explicit", W=["".join("+" if v == 1 else "-" for v in Wk.ravel()) for Wk in Wn],
                 W_source=info["source"])
    (HERE / "data" / f"{n}.json").write_text(json.dumps(d))
    out.append((n, t, w, d["kind"]))
    print(n, t, w, d["kind"], flush=True)
json.dump(out, open(HERE / "data" / "index.json", "w"))
print("PRECHECK ALL PASS", len(out))
