#!/usr/bin/env python3
"""Negative control: the archived M128 witness of order 2876 must FAIL mod 256 (gcd 128),
judged by the same lib/judge.py (mhcheck cpp + numpy, rows + columns) as every fresh witness."""
import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "discovery" / "lib"))
from judge import judge, sha256  # noqa: E402

src = HERE.parents[1] / "work" / "m128" / "mod128_2876_explicit.npz"
H = np.load(src, allow_pickle=False)["H"]
n = H.shape[0]
out = HERE / "M128_2876.packed"
np.packbits(H < 0, axis=1, bitorder="little").tofile(out)
r = judge(out, n, HERE)
out.unlink()
r.update(source=f"m256/work/m128/mod128_2876_explicit.npz (sha256 {sha256(src)})",
         expected="FAIL mod 256 with gcd 128", control_ok=(r["status"] == "FAIL" and r["rows_gcd"] == 128
                                                            and r["columns_gcd"] == 128))
(HERE / "result.json").write_text(json.dumps(r, indent=1))
print("negative control", "OK" if r["control_ok"] else "BROKEN", r["status"], r["rows_gcd"], r["columns_gcd"])
sys.exit(0 if r["control_ok"] else 1)
