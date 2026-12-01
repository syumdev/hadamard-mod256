"""Reconstruction: quaternion product GS and weighted direct inflation."""
from __future__ import annotations

import shutil
import sys
from pathlib import Path

import numpy as np

ARCH = Path(__file__).resolve().parents[1] / "archived"
sys.path.insert(0, str(ARCH))


def build(c, out: Path, WORK: Path):
    n = c["order"]; fam = c["family"]; tmp = out.parent
    if fam == "quaternion product GS":
        import product as qp
        from reconstruct import gs_stream
        T = np.array(c["T"], dtype=np.int64); W = np.array(c["W"], dtype=np.int64)
        a, b = qp.quat_corr(T, False), qp.quat_corr(W, True)
        if np.any(a[1:, 0] % 64) or np.any(b[1:, 0] % 256) or np.any((a[1:, 1:] @ b[1:, 1:].T) % 256):
            raise RuntimeError("quaternion product conditions")
        S = qp.make(T, W)
        cc = qp.scalar_corr(S)
        if cc[0] != n or np.any(cc[1:] % 256):
            raise RuntimeError("combined correlations")
        gs_stream([S.T.astype(np.int8)], n, out)
        return
    if fam == "weighted direct inflation":
        import verify_direct_weighted as vw
        vw.P = tmp
        vw.verify(dict(c["cert"]), True)
        shutil.move(tmp / f"{n}.rows.packed", out); (tmp / f"{n}.columns.packed").unlink(missing_ok=True)
        return
    raise RuntimeError(f"unknown family {fam}")
