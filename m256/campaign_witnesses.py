#!/usr/bin/env python3
"""Reconstruct the 151 explicit M256 modular base witnesses and judge each with mhcheck only.

Construction: the kit's build_witness.py, run unchanged in the scratch copy m256/work (so the
kit's own certificate files are never touched; compare KIT_SHA256_BEFORE.txt afterwards).
Judgement: ../verifier mhcheck on the packed rows, with two arithmetic engines:
  cpp    bit-packed popcount (mhcheck.cpp --packed)
  numpy  streamed float32 BLAS tiles (mhcheck.py --packed --engine numpy)
Both must report identical JSON (pair counts, gcd, histograms, failures), and both orientations
must pass mod 256. The mod-512 and exact results are recorded as information only.

Usage: campaign_witnesses.py [--orders N ...] [--reports DIR] [--keep N ...]
Appends one JSON line per order to DIR/results.jsonl; orders already PASSed there are skipped.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE / "work"
VER = HERE.parent / "verifier"
CPP = VER / "build" / "mhcheck"
PY = VER / "mhcheck.py"
MODS = ["256", "512", "0"]


def sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def strip(r):
    return {k: v for k, v in r.items() if k not in ("engine", "file")}


def judge(packed: Path, n: int, outdir: Path):
    reports = {}
    for eng in ("cpp", "numpy"):
        j = outdir / f"{n}.{eng}.json"
        ms = [x for M in MODS for x in ("-m", M)]
        if eng == "cpp":
            cmd = [str(CPP), str(packed), "--packed", str(n), *ms, "--hist", "--json", str(j)]
        else:
            cmd = [sys.executable, str(PY), str(packed), "--packed", str(n), *ms, "--engine", "numpy",
                   "--hist", "--json", str(j)]
        t = time.monotonic()
        p = subprocess.run(cmd, capture_output=True, text=True, errors="replace")
        (outdir / f"{n}.{eng}.log").write_text(p.stdout + p.stderr)
        r = json.loads(j.read_text())
        r["_exit"], r["_seconds"] = p.returncode, round(time.monotonic() - t, 1)
        reports[eng] = r
    return reports


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--orders", nargs="+", type=int)
    ap.add_argument("--reports", type=Path, default=HERE / "reports" / "witnesses")
    ap.add_argument("--keep", nargs="*", type=int, default=[2876, 3004],
                    help="orders whose packed M256 witness is kept under m256/witnesses/")
    a = ap.parse_args()
    a.reports.mkdir(parents=True, exist_ok=True)
    tmp = Path(os.environ.get("M256_TMP", HERE / "tmp"))
    tmp.mkdir(parents=True, exist_ok=True)
    rows = list(csv.DictReader((WORK / "base_certificate_index.csv").open()))
    target = {int(r["order"]): r for r in rows if r["classification"] != "classical existence"}
    if len(target) != 151:
        sys.exit(f"expected 151 modular orders, index has {len(target)}")
    orders = sorted(target) if a.orders is None else sorted(set(a.orders))
    bad = set(orders) - set(target)
    if bad:
        sys.exit(f"not modular base orders: {sorted(bad)}")
    log = a.reports / "results.jsonl"
    done = set()
    if log.exists():
        done = {json.loads(l)["order"] for l in log.open() if json.loads(l)["status"] == "PASS"}
    for n in orders:
        if n in done:
            continue
        row = target[n]
        rec = {"order": n, "round": row["round"], "construction": row["construction"],
               "certificate": row["certificate_or_reference"], "status": "FAIL"}
        t0 = time.monotonic()
        packed = tmp / f"{n}.packed"
        try:
            p = subprocess.run([sys.executable, "build_witness.py", str(n), str(packed)], cwd=WORK,
                               capture_output=True, text=True, errors="replace")
            (a.reports / f"{n}.construct.log").write_text(p.stdout + p.stderr)
            rec["construct_seconds"] = round(time.monotonic() - t0, 1)
            if p.returncode != 0 or not packed.exists():
                tail = (p.stdout + p.stderr).strip().splitlines()[-3:]
                raise RuntimeError(f"constructor exit {p.returncode}: {' | '.join(tail)}")
            rec["sha256_packed_rows"] = sha256(packed)
            rep = judge(packed, n, a.reports)
            c, q = rep["cpp"], rep["numpy"]
            rec["engines_agree"] = strip({k: v for k, v in c.items() if not k.startswith("_")}) == \
                strip({k: v for k, v in q.items() if not k.startswith("_")})
            rec["check_seconds"] = {"cpp": c["_seconds"], "numpy": q["_seconds"]}
            if c.get("malformed") or q.get("malformed"):
                raise RuntimeError("checker reported malformed input")
            exp = n * (n - 1) // 2
            for side in ("rows", "columns"):
                s = c[side]
                rec[f"{side}_pairs"] = s["pairs"]
                rec[f"{side}_gcd"] = s["gcd"]
                rec[f"{side}_pass256"] = s["moduli"]["256"]["pass"]
                rec[f"{side}_pass512"] = s["moduli"]["512"]["pass"]
                rec[f"{side}_exact"] = s["moduli"]["0"]["pass"]
                if not s["moduli"]["256"]["pass"]:
                    rec[f"{side}_first_failures_256"] = s["moduli"]["256"]["first_failures"]
                    rec[f"{side}_failing_pairs_256"] = s["moduli"]["256"]["failing_pairs"]
                if s["pairs"] != exp:
                    raise RuntimeError(f"{side}: {s['pairs']} pairs, expected {exp}")
            ok = (rec["engines_agree"] and rec["rows_pass256"] and rec["columns_pass256"])
            rec["status"] = "PASS" if ok else "FAIL"
            if not rec["engines_agree"]:
                rec["error"] = "cpp and numpy reports differ"
            elif not ok:
                rec["error"] = "congruence mod 256 fails"
            if n in a.keep:
                dst = HERE / "witnesses" / f"M256_{n}.packed"
                dst.parent.mkdir(exist_ok=True)
                shutil.copyfile(packed, dst)
                rec["kept"] = str(dst.relative_to(HERE))
        except Exception as e:  # recorded, never treated as a pass
            rec["error"] = str(e)
        finally:
            packed.unlink(missing_ok=True)
            rec["seconds"] = round(time.monotonic() - t0, 1)
            with log.open("a") as f:
                f.write(json.dumps(rec) + "\n")
            print(n, rec["status"], rec.get("rows_gcd"), rec.get("columns_gcd"), rec.get("error", ""),
                  rec["seconds"], flush=True)


if __name__ == "__main__":
    main()
