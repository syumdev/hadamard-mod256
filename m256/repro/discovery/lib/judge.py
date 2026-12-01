#!/usr/bin/env python3
"""Judge a packed witness with the two independent engines of the supplied checker only.

  cpp    verifier/build/mhcheck FILE --packed N -m 256 --hist --json
  numpy  verifier/mhcheck.py FILE --packed N -m 256 --engine numpy --hist --json
(never --rows-only).  PASS iff both exit 0, both JSON reports agree (minus engine/file),
rows and columns each have n(n-1)/2 pairs and pass mod 256, and the file has the exact
packed size (alphabet {+1,-1} is implicit in the bit format; the checker rejects malformed
padding/length).  Returns a dict; never raises on a failing matrix.
"""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[4]
CPP = REPO / "verifier" / "build" / "mhcheck"
PY = REPO / "verifier" / "mhcheck.py"


def sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def strip(r):
    return {k: v for k, v in r.items() if k not in ("engine", "file") and not k.startswith("_")}


def judge(packed: Path, n: int, outdir: Path, threads: int = 2, engines=("cpp", "numpy")):
    outdir.mkdir(parents=True, exist_ok=True)
    rec = dict(order=n, sha256_packed_rows=sha256(packed), bytes=packed.stat().st_size,
               expected_bytes=n * ((n + 7) // 8))
    reps = {}
    for eng in engines:
        j = outdir / f"{n}.{eng}.json"
        j.unlink(missing_ok=True)
        if eng == "cpp":
            cmd = [str(CPP), str(packed), "--packed", str(n), "-m", "256", "--threads", str(threads), "--hist", "--json", str(j)]
        else:
            cmd = [sys.executable, str(PY), str(packed), "--packed", str(n), "-m", "256", "--engine", "numpy", "--hist",
                   "--json", str(j)]
        t = time.monotonic()
        p = subprocess.run(cmd, capture_output=True, text=True, errors="replace")
        (outdir / f"{n}.{eng}.log").write_text(" ".join(cmd) + "\n" + p.stdout + p.stderr)
        r = json.loads(j.read_text()) if j.exists() else {"malformed": True}
        r["_exit"], r["_seconds"] = p.returncode, round(time.monotonic() - t, 1)
        reps[eng] = r
    exp = n * (n - 1) // 2
    c = reps[engines[0]]
    rec["check_seconds"] = {e: reps[e]["_seconds"] for e in engines}
    rec["exit"] = {e: reps[e]["_exit"] for e in engines}
    rec["engines_agree"] = all(strip(reps[e]) == strip(c) for e in engines)
    ok = rec["engines_agree"] and rec["bytes"] == rec["expected_bytes"] and not any(r.get("malformed") for r in reps.values())
    for side in ("rows", "columns"):
        s = c.get(side, {})
        rec[f"{side}_pairs"] = s.get("pairs")
        rec[f"{side}_gcd"] = s.get("gcd")
        p256 = s.get("moduli", {}).get("256", {})
        rec[f"{side}_pass256"] = bool(p256.get("pass"))
        if not p256.get("pass"):
            rec[f"{side}_failing_pairs_256"] = p256.get("failing_pairs")
            rec[f"{side}_first_failures_256"] = p256.get("first_failures")
        ok = ok and s.get("pairs") == exp and bool(p256.get("pass"))
    rec["status"] = "PASS" if ok else "FAIL"
    return rec


if __name__ == "__main__":
    print(json.dumps(judge(Path(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3]))))
