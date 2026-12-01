#!/usr/bin/env python3
"""Reconstruct a full binary matrix (packed rows, LSB-first, bit 1 = -1) from a FRESH
candidate JSON written by discover.py.  No archived certificate data is read.

Construction code reused (code only, never data):
  * gs_stream / packed: copied from kit build_witness.py (Round 1 GS layout), see below;
  * Round 6 constructors imported from m256/work/r6/{verify,dyadic_verify,verify_chains}.py
    (Paley seeds, seed-corner search, rank-2/4 arrays, dyadic patch, chain expansion);
  * later-round constructors are imported from their round directories in the same way.
The audit hook installed by sandbox.install_recon() refuses to open any non-.py file under
kit256/, m256/work/, addendum256/ (so no certificate JSON/log can be read), and logs opens.

Usage: reconstruct.py CANDIDATE.json OUT.packed
"""
from __future__ import annotations

import json
import os
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
WORK = REPO / "m256" / "work"
sys.path.insert(0, str(HERE))

import groups  # noqa: E402


def need(x, msg):
    if not bool(x):
        raise RuntimeError(msg)


# --- copied verbatim (modulo formatting) from kit256/build_witness.py ---------------------
def packed(H, n, out):
    need(H.shape == (n, n), 'wrong witness size'); need(np.all((H == 1) | (H == -1)), 'nonbinary witness')
    with out.open('wb') as f:
        for i in range(0, n, 128):
            np.packbits(H[i:i + 128] < 0, axis=1, bitorder='little').tofile(f)


def gs_stream(W, n, out):
    W = [np.asarray(w) for w in W]; m = [w.shape[1] for w in W]; L = sum(m)
    need(4 * L == n and all(w.shape == (4, l) and np.all(abs(w) == 1) for w, l in zip(W, m)), 'invalid words')
    edges = np.r_[0, np.cumsum(m)]; j = np.arange(L)
    rev = np.concatenate([edges[k] + (-np.arange(l)) % l for k, l in enumerate(m)])
    tab = [[(0, 0, 0, 1), (1, 0, 1, -1), (2, 0, 1, -1), (3, 0, 1, -1)], [(1, 0, 1, 1), (0, 0, 0, 1), (3, 1, 1, -1), (2, 1, 1, 1)],
           [(2, 0, 1, 1), (3, 1, 1, 1), (0, 0, 0, 1), (1, 1, 1, -1)], [(3, 0, 1, 1), (2, 1, 1, -1), (1, 1, 1, 1), (0, 0, 0, 1)]]
    with out.open('wb') as f:
        for quad in range(4):
            for lo in range(0, L, 128):
                rr = np.arange(lo, min(lo + 128, L)); block = np.empty((len(rr), n), np.int8)
                for q, (w, tr, rv, sg) in enumerate(tab[quad]):
                    A = np.full((len(rr), L), sg, np.int8); cc = rev if rv else j
                    for k, l in enumerate(m):
                        ri = np.flatnonzero((rr >= edges[k]) & (rr < edges[k + 1])); ci = np.flatnonzero((cc >= edges[k]) & (cc < edges[k + 1]))
                        if len(ri):
                            d = (cc[ci][None, :] - rr[ri][:, None]) % l
                            A[np.ix_(ri, ci)] = sg * W[k][w, (-d) % l if tr else d]
                    block[:, q * L:(q + 1) * L] = A
                np.packbits(block < 0, axis=1, bitorder='little').tofile(f)
# -------------------------------------------------------------------------------------------


def border_build(W):
    """Copied from kit r2/mod256_round2/verify_border.py build() (bordered GS, proof 5.2)."""
    m = W.shape[1]; j = np.arange(m); ix = (j[None, :] - j[:, None]) % m; rev = (-j) % m
    A, B, C, D = [w[ix].astype(np.int8) for w in W]
    G = np.block([[A, -B[:, rev], -C[:, rev], -D[:, rev]], [B[:, rev], A, -D.T[:, rev], C.T[:, rev]],
                  [C[:, rev], D.T[:, rev], A, -B.T[:, rev]], [D[:, rev], -C.T[:, rev], B.T[:, rev], A]])
    F = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]], dtype=np.int8)
    K = 2 * np.eye(4, dtype=np.int8) - np.ones((4, 4), dtype=np.int8); E = -(K @ F.T) // 2
    H = np.block([[K, np.repeat(E, m, axis=1)], [np.repeat(F, m, axis=0), G]])
    need(H.shape == (4 * m + 4, 4 * m + 4) and np.all(abs(H) == 1), "bordered shape/binary")
    return H


def enter(d: Path):
    sys.path.insert(0, str(d))


def r6():
    enter(WORK / "r6")
    import verify as v
    import dyadic_verify as dv
    import verify_chains as vc
    return v, dv, vc


def build_patch_step_K(rec, v, dv):
    t, p = rec["t"], rec["p"]
    if rec.get("kind") == "dyadic":
        return dv.patch(rec, True)
    W, da, db, ra, rb, _ = v.words(rec)  # asserts sums and every actual group shift
    R = (ra[:, None] * rec["b"] + rb[None, :]).ravel()
    idx = (da[:, None, :, None] * rec["b"] + db[None, :, None, :]).reshape(p, p)
    return v.array([w[idx].astype(np.int8) for w in W], R)


def build(c, out: Path):
    n = c["order"]
    fam = c["family"]
    if fam == "cyclotomic GS":
        sch = tuple(tuple(x) for x in c["scheme"])
        W = groups.words(sch, c["masks"])
        groups.exact_check(W, 256, expect=0)
        gs_stream([W], n, out)
        return
    if fam == "bordered GS":
        sch = tuple(tuple(x) for x in c["scheme"])
        import fam_cyclo
        fam_cyclo.check_border(sch, c["masks"])
        packed(border_build(groups.words(sch, c["masks"])), n, out)
        return
    if fam == "multigroup GS":
        import fam_multigroup as fm
        fm.check_local(c)
        Ws = []
        for g in c["groups"]:
            W = groups.words(tuple(tuple(x) for x in g["scheme"]), g["masks"])
            Ws += [W] * g["count"]
        gs_stream(Ws, n, out)
        return
    if fam in ("rank-2/4 inflation", "dyadic rank-8 inflation", "iterated inflation"):
        v, dv, vc = r6()
        steps = c["steps"]
        s = c["s"]
        need(n == s + sum(st["t"] * (st["p"] - 1) for st in steps), "order arithmetic")
        H = v.paley(s, *c["seed"])
        if len(steps) == 1:
            st = dict(steps[0]); t, p = st["t"], st["p"]
            A = dv.skew(t) if st.get("kind") == "dyadic" else v.corner(t)
            H = v.seed_corner(H, A)  # raises AssertionError('corner missing') if absent
            K = build_patch_step_K(st, v, dv)
            X = np.block([[K, np.repeat(H[:t, t:], p, axis=0)], [np.repeat(H[t:, :t], p, axis=1), H[t:, t:]]])
            del H, K
        else:
            H = v.seed_corner(H, vc.local_corner(steps[0]))
            for st in steps:
                H = vc.expand(H, st)
            X = H
        packed(X, n, out)
        return
    import recon_later
    recon_later.build(c, out, WORK)


def main():
    if not __debug__:
        raise RuntimeError("run without python -O (upstream constructors use assertions)")
    cand, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    import sandbox
    sandbox.install_recon(out.parent, allow=[cand])
    c = json.loads(cand.read_text())
    out.unlink(missing_ok=True)
    cwd = os.getcwd()
    try:
        build(c, out)
    finally:
        os.chdir(cwd)
    n = c["order"]
    need(out.stat().st_size == n * ((n + 7) // 8), "packed size mismatch")
    print("BUILT", n, out, flush=True)


if __name__ == "__main__":
    main()
