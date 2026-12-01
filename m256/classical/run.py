#!/usr/bin/env python3
"""Classical-input campaign: build each of the 852 ordinary Hadamard base inputs of the M256 proof
and judge it with mhcheck (exact, -m 0, rows and columns).

Engines: C++ popcount (--threads 4) for every order; Python numpy (streamed float32 BLAS) for
orders <= --numpy-max (default 16000). Both must produce identical reports when both run.
Results append to results.jsonl; orders already PASS there are skipped (resumable).

Usage: run.py [--orders N ...] [--methods paley png cw] [--numpy-max 16000]
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
M256 = HERE.parent
VER = M256.parent / "verifier"
CPP = VER / "build" / "mhcheck"
PY = VER / "mhcheck.py"
SCRATCH = Path(os.environ.get("CLASSICAL_TMP",
                              "$TMP/"
                              "b31b917b-568d-4e38-b2d6-c2194c7830b9/scratchpad/classical"))
PNG_CACHE = HERE / "png_cache"
sys.path.insert(0, str(HERE))
import construct  # noqa: E402

ENV = dict(os.environ, VECLIB_MAXIMUM_THREADS="2", OMP_NUM_THREADS="2", OPENBLAS_NUM_THREADS="2")


def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def classical_orders():
    rows = list(csv.DictReader((M256 / "work" / "base_certificate_index.csv").open()))
    return {int(r["order"]): r["construction"] for r in rows if r["classification"] == "classical existence"}


def method_for(n):
    if construct.factor_prime_power(n - 1) and (n - 1) % 4 == 3:
        return "paley"
    if n % 2 == 0 and (n // 2 - 1) % 4 == 1 and construct.factor_prime_power(n // 2 - 1):
        return "paley"
    if n <= 10000:
        return "png"
    return "cw"


def fetch_png(n):
    PNG_CACHE.mkdir(exist_ok=True)
    name = f"Hadamard_{n:04d}.png"
    dst = PNG_CACHE / name
    if not dst.exists():
        url = f"https://www.math74.com/Hadamard/0{(n - 1) // 1000}/{name}"
        req = urllib.request.Request(url, headers={"User-Agent": "m256-classical-audit"})
        with urllib.request.urlopen(req, timeout=120) as r:
            data = r.read()
        dst.write_bytes(data)
    return dst


def strip(r):
    return {k: v for k, v in r.items() if k not in ("engine", "file")}


def mh(engine, packed, n, j):
    if engine == "cpp":
        cmd = [str(CPP), str(packed), "--packed", str(n), "-m", "0", "--threads", "4", "--json", str(j)]
    else:
        cmd = [sys.executable, str(PY), str(packed), "--packed", str(n), "-m", "0", "--engine", "numpy",
               "--json", str(j)]
    t = time.monotonic()
    p = subprocess.run(cmd, capture_output=True, text=True, errors="replace", env=ENV)
    r = json.loads(Path(j).read_text())
    Path(j).unlink()
    return r, p.returncode, round(time.monotonic() - t, 1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--orders", nargs="+", type=int)
    ap.add_argument("--methods", nargs="+", default=["paley", "png", "cw"])
    ap.add_argument("--numpy-max", type=int, default=16000)
    ap.add_argument("--log", type=Path, default=HERE / "results.jsonl")
    a = ap.parse_args()
    SCRATCH.mkdir(parents=True, exist_ok=True)
    cl = classical_orders()
    if len(cl) != 852:
        sys.exit(f"expected 852 classical orders, found {len(cl)}")
    orders = sorted(cl) if a.orders is None else sorted(set(a.orders) & set(cl))
    done = set()
    if a.log.exists():
        for l in a.log.open():
            r = json.loads(l)
            if r["status"] == "PASS":
                done.add(r["order"])
    for n in orders:
        meth = method_for(n)
        if n in done or meth not in a.methods:
            continue
        rec = {"order": n, "index_construction": cl[n], "method": meth, "status": "FAIL"}
        t0 = time.monotonic()
        packed = SCRATCH / f"{n}.packed"
        try:
            if meth == "paley":
                rec["recipe"] = construct.paley(n, packed)
            elif meth == "png":
                src = fetch_png(n)
                rec["png_sha256"] = sha256(src)
                rec["png_url"] = f"https://www.math74.com/Hadamard/0{(n - 1) // 1000}/{src.name}"
                rec["recipe"] = construct.png(n, src, packed)
            else:
                import large
                rec["recipe"] = large.build(n, packed)
            rec["construct_seconds"] = round(time.monotonic() - t0, 1)
            if packed.stat().st_size != n * ((n + 7) // 8):
                raise RuntimeError("packed size mismatch")
            rec["sha256_packed_rows"] = sha256(packed)
            c, ce, ct = mh("cpp", packed, n, SCRATCH / f"{n}.cpp.json")
            rec["cpp"] = {"exit": ce, "seconds": ct, "pass": c.get("pass"), "rows_gcd": c["rows"]["gcd"],
                          "columns_gcd": c["columns"]["gcd"], "pairs": c["rows"]["pairs"]}
            ok = ce == 0 and c.get("pass") is True and c["rows"]["pairs"] == n * (n - 1) // 2
            if not ok:
                rec["first_failures"] = c["rows"]["moduli"]["0"]["first_failures"][:3]
            if n <= a.numpy_max:
                q, qe, qt = mh("numpy", packed, n, SCRATCH / f"{n}.np.json")
                agree = strip(q) == strip(c)
                rec["numpy"] = {"exit": qe, "seconds": qt, "pass": q.get("pass"), "agree_with_cpp": agree}
                ok = ok and agree and qe == 0
                rec["engines"] = ["cpp", "numpy"]
            else:
                rec["engines"] = ["cpp"]
            rec["status"] = "PASS" if ok else "FAIL"
        except Exception as e:
            rec["error"] = f"{type(e).__name__}: {e}"
        finally:
            packed.unlink(missing_ok=True)
            rec["seconds"] = round(time.monotonic() - t0, 1)
            with a.log.open("a") as f:
                f.write(json.dumps(rec) + "\n")
            print(n, meth, rec["status"], rec.get("error", ""), rec["seconds"], flush=True)


if __name__ == "__main__":
    main()
