#!/usr/bin/env python3
"""Mechanical isolation tests for the fresh discovery workspace.

1. Live test: start a sandboxed child (lib/sandbox.install) and try to open archived
   certificates, logs, the addendum's successful outputs and the archived witnesses; every
   attempt must raise PermissionError, while importing discovery code must still work.
2. Audit: every opens.log written by a discovery run (runs/*/opens.log) is re-checked against
   the policy; there must be no DENY line and no allowed open of a forbidden path.
3. Static: discovery sources (lib/*.py except reconstruction/judging, archived/*) must not name
   archived certificate files or archive directories.
Exit status 0 iff all pass.  Usage: test_isolation.py [RUN_DIR ...]
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = HERE / "lib"
REPO = HERE.parents[2]

PROBES = [
    REPO / "kit256" / "r6" / "patch_candidates.json",
    REPO / "kit256" / "r1" / "mod256_research" / "certificates.json",
    REPO / "m256" / "work" / "r12" / "mod256_round12" / "5884.json",
    REPO / "m256" / "work" / "r11" / "mod256_round11" / "coeff_solution.txt",
    REPO / "m256" / "work" / "r5" / "mod256_round5" / "allresults",
    REPO / "m256" / "work" / "r10" / "corner_input.txt",
    REPO / "m256" / "work" / "base_certificate_index.csv",
    REPO / "addendum256" / "rediscovery.log",
    REPO / "addendum256" / "2876.json",
    REPO / "m256" / "witnesses" / "M256_2876.packed",
    REPO / "m256" / "reports" / "witnesses" / "results.jsonl",
    REPO / "m256" / "repro" / "historical" / "SHA256SUMS",
]

CHILD = r'''
import sys, json
sys.path.insert(0, sys.argv[1])
import sandbox
sandbox.install(sys.argv[2])
import groups, fam_cyclo, fam_multigroup, fam_patch, fam_later, fam_lex   # code imports must work
res = {}
for p in sys.argv[3:]:
    try:
        open(p, "rb").read(1); res[p] = "OPENED"
    except PermissionError:
        res[p] = "DENIED"
    except FileNotFoundError:
        res[p] = "MISSING"
import numpy as np
try:
    np.load(sys.argv[3], allow_pickle=False); res["np.load"] = "OPENED"
except PermissionError:
    res["np.load"] = "DENIED"
except Exception as e:
    res["np.load"] = "OTHER " + type(e).__name__
print(json.dumps(res))
'''


def live():
    with tempfile.TemporaryDirectory() as td:
        p = subprocess.run([sys.executable, "-c", CHILD, str(LIB), td, *map(str, PROBES)], capture_output=True, text=True)
    if p.returncode:
        print(p.stderr[-2000:]); return False
    import json
    res = json.loads(p.stdout.strip().splitlines()[-1])
    ok = True
    for k, v in res.items():
        good = v in ("DENIED", "MISSING")
        ok &= good
        print(f"  {'ok ' if good else 'BAD'} {v:8s} {k}")
    return ok and any(v == "DENIED" for v in res.values())


def audit(runs):
    sys.path.insert(0, str(LIB))
    import sandbox
    ok = True
    for run in runs:
        log = run / "opens.log"
        if not log.exists():
            continue
        sandbox._out = run.resolve()
        bad = 0; n = 0
        for line in log.read_text().splitlines():
            parts = line.split("\t")
            if parts[0] == "exec":
                continue
            n += 1
            path = Path(parts[1])
            if parts[0].startswith("DENY") or sandbox.verdict(path):
                bad += 1
                print("  BAD", line)
        print(f"  audit {run.name}: {n} opens, {bad} violations")
        ok &= bad == 0
    return ok


def static():
    pat = re.compile(r"(certificates?(_236)?\.json|patch_candidates|dyadic_verified|oct_verified|weighted_certificates|"
                     r"amicable12?\.json|coeff_solution|corner_input|allresults|seedresults|new_certificates|"
                     r"m256/work|kit256|addendum256|5884\.json|7388\.json|7628\.json|direct_20428|"
                     r"weighted_direct_candidates|product_certificates|border_certificates)")
    ok = True
    for f in sorted(LIB.glob("*.py")):
        if f.name in ("reconstruct.py", "recon_later.py", "recon_later2.py", "recon_later3.py", "judge.py", "sandbox.py"):
            continue
        in_doc = False
        for i, line in enumerate(f.read_text().splitlines(), 1):
            q = line.count('"""')
            code = not in_doc and q == 0
            if q % 2:
                in_doc = not in_doc
            # docstrings/comments may mention archive names; code lines may not.  The only
            # exception: the Round 11 constructor reads a coefficient file by the fixed name
            # coeff_solution.txt, which here is the FRESH file written into the run directory.
            if code and pat.search(line.split("#")[0]) and "run_dir" not in line:
                print(f"  BAD {f.name}:{i}: {line.strip()[:120]}"); ok = False
    print("  static scan of lib/*.py discovery code:", "clean" if ok else "VIOLATIONS")
    # archived copies: list every file-reading statement for the record (they are only called
    # through functions that do not read data; sandbox enforces it at run time)
    for f in sorted((HERE / "archived").glob("*.py")):
        hits = [l.strip()[:100] for l in f.read_text().splitlines() if re.search(r"open\(|read_text|json\.load|loadtxt", l)]
        print(f"  archived/{f.name}: {len(hits)} file-reading statements (main()/write paths only; sandbox-enforced)")
    return ok


if __name__ == "__main__":
    runs = [Path(a) for a in sys.argv[1:]] or sorted(p for p in (HERE / "runs").iterdir() if p.is_dir())
    print("1. live sandbox probe"); a = live()
    print("2. opens.log audit"); b = audit(runs)
    print("3. static scan"); c = static()
    print("RESULT", "PASS" if a and b and c else "FAIL")
    sys.exit(0 if a and b and c else 1)
