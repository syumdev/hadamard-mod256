"""Reconstruction for later-round families from FRESH candidates.

Archived constructor code is imported (code only) and redirected to write into the run's own
verify directory by overriding the module-level output path P; no archived data is read.
"""
from __future__ import annotations

import shutil
import sys
from pathlib import Path

ARCH = Path(__file__).resolve().parents[1] / "archived"


def _take(outdir: Path, n: int, out: Path):
    rows = outdir / f"{n}.rows.packed"
    if not rows.exists():
        raise RuntimeError("constructor did not write rows")
    shutil.move(rows, out)
    (outdir / f"{n}.columns.packed").unlink(missing_ok=True)


def build(c, out: Path, WORK: Path):
    n = c["order"]
    fam = c["family"]
    tmp = out.parent
    if fam == "weighted conference inflation":
        sys.path.insert(0, str(ARCH))
        import conference_4348 as cv
        cv.P = tmp
        cv.verify(dict(c["cert"]), True)
        _take(tmp, n, out)
        return
    if fam == "octonion inflation":
        sys.path.insert(0, str(WORK / "r7"))      # oct_verify + its inherited verify.py (code)
        import oct_verify as ov
        ov.P = tmp
        ov.validate(dict(c["cert"]), True)
        _take(tmp, n, out)
        return
    import recon_later2
    recon_later2.build(c, out, WORK)
