#!/usr/bin/env python3
"""Fresh rediscovery campaign orchestrator (NOT sandboxed; it never feeds archive data to discovery).

  campaign.py discover --run RUN --orders ... [discover.py options]   (sandboxed subprocess)
  campaign.py verify   --run RUN [--orders ...] [--workers 3]
  campaign.py collect                                                  (rebuild results.jsonl)

verify: for every order with candidates in RUN/cands/N.json, in order, write the single
candidate to RUN/verify/N/cand_k.json, reconstruct it (lib/reconstruct.py, its own sandbox),
judge the packed rows with mhcheck (cpp + numpy, rows + columns, mod 256), and compare with the
archived witness:
  identical        sha256 of packed rows equals the archived witness's (m256/reports/witnesses)
  rowset-equal     same multiset of rows (archived witness rebuilt by kit build_witness.py in
                   the scratch copy m256/work, only at comparison time, after the verdict)
  different-valid  otherwise
Stops at the first PASS per order.  Appends to RUN/verify.jsonl.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = HERE / "lib"
REPO = HERE.parents[2]
WORK = REPO / "m256" / "work"
ARCH_RESULTS = REPO / "m256" / "reports" / "witnesses" / "results.jsonl"
sys.path.insert(0, str(LIB))
from judge import judge, sha256  # noqa: E402

ENV = dict(os.environ, OMP_NUM_THREADS="2", OPENBLAS_NUM_THREADS="2", VECLIB_MAXIMUM_THREADS="2",
           MKL_NUM_THREADS="2", PYTHONDONTWRITEBYTECODE="1")
ENV.pop("PYTHONOPTIMIZE", None)


def file_hash(paths):
    h = hashlib.sha256()
    for p in paths:
        h.update(Path(p).read_bytes())
    return h.hexdigest()[:16]


def archived_sha():
    out = {}
    for l in ARCH_RESULTS.open():
        r = json.loads(l)
        if r["status"] == "PASS":
            out[r["order"]] = r["sha256_packed_rows"]
    return out


def row_digests(packed: Path, n: int):
    w = (n + 7) // 8
    out = []
    with packed.open("rb") as f:
        while True:
            b = f.read(w * 4096)
            if not b:
                break
            for i in range(0, len(b), w):
                out.append(hashlib.blake2b(b[i:i + w], digest_size=16).digest())
    out.sort()
    return out


def compare(n, packed: Path, vdir: Path, arch):
    mine = sha256(packed)
    if arch.get(n) == mine:
        return "identical", None
    # rebuild the archived witness only now (comparison stage, after the mhcheck verdict)
    ref = vdir / f"archived_{n}.packed"
    p = subprocess.run([sys.executable, "build_witness.py", str(n), str(ref)], cwd=WORK, capture_output=True,
                       text=True, env=ENV)
    if p.returncode or not ref.exists():
        return "different-valid (archived rebuild failed)", p.stderr[-300:]
    try:
        if sha256(ref) != arch.get(n):
            note = "archived rebuild sha differs from archived campaign record"
        else:
            note = None
        same = row_digests(ref, n) == row_digests(packed, n)
    finally:
        ref.unlink(missing_ok=True)
    return ("rowset-equal" if same else "different-valid"), note


import threading  # noqa: E402
BIG = threading.Semaphore(1)  # at most one dense reconstruction above 25000 at a time (memory)


def verify_order(n, run: Path, arch, keep=False, timeout=7200):
    fam = json.loads((run / "cands" / f"{n}.json").read_text())[0].get("family", "")
    if n > 25000 and "inflation" in fam:   # dense in-memory assemblies only; GS rows are streamed
        with BIG:
            return _verify_order(n, run, arch, keep, timeout)
    return _verify_order(n, run, arch, keep, timeout)


def _verify_order(n, run: Path, arch, keep=False, timeout=7200):
    cands = json.loads((run / "cands" / f"{n}.json").read_text())
    vdir = run / "verify" / str(n)
    vdir.mkdir(parents=True, exist_ok=True)
    recs = []
    for k, c in enumerate(cands):
        cf_ = vdir / f"cand_{k}.json"
        cf_.write_text(json.dumps(c, indent=1))
        out = vdir / f"{n}.packed"
        t0 = time.monotonic()
        cmd = [sys.executable, str(LIB / "reconstruct.py"), str(cf_), str(out)]
        rec = dict(kind="verification", order=n, candidate=k, family=c.get("family"), discovery=c.get("discovery"),
                   command=" ".join(cmd[1:]), recon_code_hash=file_hash(sorted(LIB.glob("*.py"))),
                   time=time.strftime("%Y-%m-%dT%H:%M:%S"))
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=ENV)
            (vdir / f"recon_{k}.log").write_text(p.stdout + p.stderr)
            rec["recon_seconds"] = round(time.monotonic() - t0, 1)
            if p.returncode or not out.exists():
                rec.update(status="RECON_FAIL", error=(p.stdout + p.stderr).strip().splitlines()[-1:])
                recs.append(rec)
                continue
            j = judge(out, n, vdir)
            rec.update({k2: v for k2, v in j.items() if k2 != "order"})
            if j["status"] == "PASS":
                rec["comparison"], rec["comparison_note"] = compare(n, out, vdir, arch)
            recs.append(rec)
            if j["status"] == "PASS":
                break
        except subprocess.TimeoutExpired:
            rec.update(status="RECON_TIMEOUT", timeout_s=timeout)
            recs.append(rec)
        finally:
            if not keep:
                out.unlink(missing_ok=True)
    with (run / "verify.jsonl").open("a") as f:
        for r in recs:
            f.write(json.dumps(r) + "\n")
    last = recs[-1] if recs else {}
    return n, last.get("status"), last.get("comparison"), last.get("rows_gcd"), last.get("columns_gcd")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["discover", "verify"])
    ap.add_argument("--run", type=Path, required=True)
    ap.add_argument("--orders", type=int, nargs="*")
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--keep", action="store_true")
    a, rest = ap.parse_known_args()
    run = a.run.resolve()
    run.mkdir(parents=True, exist_ok=True)
    if a.cmd == "discover":
        cmd = [sys.executable, str(LIB / "discover.py"), "--run", str(run), "--orders", *map(str, a.orders), *rest]
        with (run / "discover_commands.txt").open("a") as f:
            f.write(time.strftime("%Y-%m-%dT%H:%M:%S ") + " ".join(cmd[1:]) + "\n")
        sys.exit(subprocess.call(cmd, env=ENV))
    arch = archived_sha()
    done = set()
    if (run / "verify.jsonl").exists():
        done = {json.loads(l)["order"] for l in (run / "verify.jsonl").open()
                if json.loads(l).get("status") == "PASS"}
    orders = a.orders or sorted(int(p.stem) for p in (run / "cands").glob("*.json"))
    orders = [n for n in orders if n not in done and (run / "cands" / f"{n}.json").exists()]
    orders.sort(key=lambda n: -n)  # big first so the tail is short
    with cf.ThreadPoolExecutor(a.workers) as ex:
        for res in ex.map(lambda n: verify_order(n, run, arch, a.keep), orders):
            print(*res, flush=True)


if __name__ == "__main__":
    main()
