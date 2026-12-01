"""Reconstruction for lexicographic / amicable / complex / quaternion / weighted candidates."""
from __future__ import annotations

import shutil
import sys
from pathlib import Path

import numpy as np

ARCH = Path(__file__).resolve().parents[1] / "archived"
sys.path.insert(0, str(ARCH))


def packed(H, n, out):
    if H.shape != (n, n) or not np.all((H == 1) | (H == -1)):
        raise RuntimeError("bad matrix")
    with out.open("wb") as f:
        for i in range(0, n, 128):
            np.packbits(H[i:i + 128] < 0, axis=1, bitorder="little").tofile(f)


def lex_seed(c):
    import base
    from groups import words
    s, si = c["s"], c["seed"]
    if si["kind"].startswith("Paley"):
        return base.paley(s, "I" if si["kind"] == "Paley I" else "II", si["q"])
    sch = tuple(tuple(x) for x in si["scheme"])
    W = words(sch, si["masks"])
    from groups import exact_check
    exact_check(W, 256, expect=0)
    q = s // 4; x = np.arange(q); idx = (x[None, :] - x[:, None]) % q
    return base.array([w[idx].astype(np.int8) for w in W], (-x) % q)


def build(c, out: Path, WORK: Path):
    n = c["order"]; fam = c["family"]; tmp = out.parent
    if fam == "lexicographic inflation":
        import fam_lex
        H = lex_seed(c)
        Q = fam_lex.conference(c["q"])
        K, A, Hc, idx = fam_lex.lex1_patch(H, Q, c["a"], c["b"], c["corner"])
        t, p = len(Q), c["p"]
        Kbig = K[idx].transpose(2, 0, 3, 1).reshape(t * p, t * p).astype(np.int8)
        X = np.block([[Kbig, np.repeat(Hc[:t, t:], p, axis=0)], [np.repeat(Hc[t:, :t], p, axis=1), Hc[t:, t:]]])
        packed(X, n, out)
        return
    if fam == "amicable inflation":
        import fam_lex, solve
        solve.P = tmp
        Mc, Nc = fam_lex.amic_coeffs(np.array(c["A0"]), np.array(c["B0"]))
        solve.build(n, Mc, Nc, dict(c["corner"]))
        rows = tmp / f"{n}.rows.packed"
        shutil.move(rows, out); (tmp / f"{n}.columns.packed").unlink(missing_ok=True)
        return
    if fam == "complex inflation":
        import verify_236 as cx
        cx.P = tmp
        F = np.array(c["F"], dtype=np.int64).reshape(16, 16, 2)
        (tmp / "coeff_solution.txt").write_text("\n".join(" ".join(f"{a} {b}" for a, b in row) for row in F) + "\n")
        cx.run(n, dict(c["cert"]), True)
        shutil.move(tmp / f"{n}.rows.packed", out); (tmp / f"{n}.columns.packed").unlink(missing_ok=True)
        return
    import recon_later3
    recon_later3.build(c, out, WORK)
