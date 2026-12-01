#!/usr/bin/env python3
"""Run the general checker (mhcheck) over the matrices of the mod-128 proof.

Matrices are built with the audit's construction code (independent_audit/src: certificates ->
matrices) and then judged only by mhcheck: the C++ engine plus the Python numpy engine, and for the
exceptional witnesses also the bigint engine. No audit verifier is called.

  A. the three exceptional witnesses 2396, 2876, 3004 (from certificates) and the supplied 2876 NPZ:
     must pass mod 128; the gcd and mod-256 result are recorded
  B. all 201 base orders: ordinary ones must be exact Hadamard (-m 0), exceptional ones mod 128
  C. every order 4L <= --max-order produced by construct_hadamard, plus the tensor doublings of the
     exceptional orders: must pass mod 128

Usage: verify_mod128.py [--max-order 4000] [--out DIR]
Writes DIR/results.jsonl (one line per check) and DIR/summary.json. Exit 0 iff every check passes.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
VER = os.path.dirname(HERE)
AUDIT = os.path.join(VER, "..", "independent_audit")
sys.path.insert(0, os.path.join(AUDIT, "src"))

from compose import construct_hadamard  # noqa: E402
from ledger import SOURCE_TABLE, base_set, plan  # noqa: E402
from library import base, coupling_for  # noqa: E402

CPP = os.path.join(VER, "build", "mhcheck")
PY = os.path.join(VER, "mhcheck.py")
EXC = (2396, 2876, 3004)
MODS = [0, 128, 256]


def mhcheck(path, engine):
    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as t:
        j = t.name
    ms = [x for M in MODS for x in ("-m", str(M))]
    if engine == "cpp":
        cmd = [CPP, path, *ms, "--json", j]
    else:
        cmd = [sys.executable, PY, path, *ms, "--engine", engine, "--json", j]
    p = subprocess.run(cmd, capture_output=True, text=True, errors="replace")
    with open(j) as f:
        r = json.load(f)
    os.unlink(j)
    r["exit"] = p.returncode
    return r


def summarize(r):
    if r.get("malformed"):
        return {"malformed": True}
    out = {"gcd_rows": r["rows"]["gcd"], "gcd_cols": r["columns"]["gcd"]}
    for M in MODS:
        out[f"pass_{M}"] = r["rows"]["moduli"][str(M)]["pass"] and r["columns"]["moduli"][str(M)]["pass"]
    return out


def leaves(p):
    if p["type"] == "base":
        return {p["order"]}
    kids = p.get("children") or [p["child"]]
    return set().union(*(leaves(c) for c in kids))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-order", type=int, default=4000)
    ap.add_argument("--out", default=os.path.join(VER, "reports", "mod128"))
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    work = tempfile.mkdtemp()
    log = open(os.path.join(a.out, "results.jsonl"), "w")
    rows_by_a = {r[0] % 128: r for r in SOURCE_TABLE}
    bs = base_set(SOURCE_TABLE)
    failures, counts = [], {"A": 0, "B": 0, "C": 0}
    t0 = time.time()

    def judge(part, n, H, kind, engines, requirement):
        """requirement: 'exact' or 'mod128'."""
        if H.shape != (n, n):
            failures.append({"part": part, "order": n, "error": f"shape {H.shape}"})
            return
        path = os.path.join(work, f"H{n}.npy")
        np.save(path, np.asarray(H, dtype=np.int8), allow_pickle=False)
        res = {e: summarize(mhcheck(path, e)) for e in engines}
        os.unlink(path)
        first = res[engines[0]]
        agree = all(res[e] == first for e in engines)
        need = "pass_0" if requirement == "exact" else "pass_128"
        ok = agree and not first.get("malformed") and first[need]
        rec = {"part": part, "order": n, "kind": kind, "requirement": requirement, "engines": engines,
               "agree": agree, **first, "ok": ok}
        log.write(json.dumps(rec) + "\n")
        log.flush()
        counts[part] += 1
        if not ok:
            failures.append(rec)
            print("  FAIL", rec, flush=True)

    print("[A] exceptional witnesses (three engines)", flush=True)
    for n in EXC:
        H, meta = base(n)
        judge("A", n, H, "exception-certificate", ["cpp", "numpy", "bigint"], "mod128")
    supplied = os.path.join(VER, "..", "kit", "upstream", "mod128_2876_explicit.npz")
    Hs = np.load(supplied, allow_pickle=False)["H"]
    judge("A", 2876, Hs, "supplied-npz", ["cpp", "numpy", "bigint"], "mod128")
    if not np.array_equal(Hs.astype(np.int8), base(2876)[0]):
        failures.append({"part": "A", "order": 2876, "error": "supplied NPZ differs from certificate rebuild"})

    print(f"[B] {len(bs)} base orders", flush=True)
    for k, n in enumerate(sorted(bs)):
        H, meta = base(n)
        req = "mod128" if n in EXC else "exact"
        judge("B", n, H, meta["source"], ["cpp", "numpy"], req)
        if k % 25 == 0:
            print(f"  {k}/{len(bs)} n={n} {time.time() - t0:.0f}s", flush=True)

    orders = [N for N in range(4, a.max_order + 1, 4) if N not in bs]
    orders += [N for N in range(a.max_order + 4, 12001, 4) if leaves(plan(N, rows_by_a)) & set(EXC)]
    print(f"[C] {len(orders)} composed/tensor orders", flush=True)
    for k, N in enumerate(orders):
        H, dag = construct_hadamard(N, base_provider=base, coupling_provider=coupling_for)
        judge("C", N, H, dag["nodes"][dag["root"]]["type"], ["cpp", "numpy"], "mod128")
        if k % 50 == 0:
            print(f"  {k}/{len(orders)} N={N} {time.time() - t0:.0f}s", flush=True)
    log.close()

    recs = [json.loads(l) for l in open(os.path.join(a.out, "results.jsonl"))]
    summary = {
        "checks": len(recs), "by_part": counts, "failures": len(failures),
        "max_order": max(r["order"] for r in recs), "seconds": round(time.time() - t0),
        "exact": sum(1 for r in recs if r.get("pass_0")),
        "mod128_only": sum(1 for r in recs if r.get("pass_128") and not r.get("pass_0")),
        "pass_256": sum(1 for r in recs if r.get("pass_256")),
        "fail_256_not_exact": sorted({r["order"] for r in recs if r.get("pass_128") and not r.get("pass_256")}),
        "gcd_values": sorted({r["gcd_rows"] for r in recs if "gcd_rows" in r}),
        "first_failures": failures[:10],
    }
    json.dump(summary, open(os.path.join(a.out, "summary.json"), "w"), indent=1)
    print(json.dumps({k: v for k, v in summary.items() if k != "fail_256_not_exact"}, indent=1))
    print("ALL PASS" if not failures else f"{len(failures)} FAILURES")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
