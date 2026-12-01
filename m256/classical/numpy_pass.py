#!/usr/bin/env python3
"""Second-engine pass for orders verified by C++ only: rebuild the matrix with the same constructor,
require the same packed-row SHA-256 as the C++ run, then run BOTH engines again and require identical
reports. Appends to results_numpy.jsonl (resumable)."""
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run  # noqa: E402
import construct  # noqa: E402

log = HERE / "results_numpy.jsonl"
done = {json.loads(l)["order"] for l in log.open()} if log.exists() else set()
latest = {}
for f in ("results.jsonl", "results_cw.jsonl"):
    for l in (HERE / f).open():
        r = json.loads(l)
        if r["status"] == "PASS":
            latest[r["order"]] = r
todo = sorted(n for n, r in latest.items() if r.get("engines") == ["cpp"] and n not in done)
for n in todo:
    r = latest[n]
    t0 = time.monotonic()
    packed = run.SCRATCH / f"{n}.np.packed"
    rec = {"order": n, "status": "FAIL"}
    try:
        if r["method"] == "paley":
            construct.paley(n, packed)
        else:
            import large
            large.build(n, packed)
        sha = run.sha256(packed)
        rec["sha_match"] = sha == r["sha256_packed_rows"]
        c, ce, ct = run.mh("cpp", packed, n, run.SCRATCH / f"{n}.c2.json")
        q, qe, qt = run.mh("numpy", packed, n, run.SCRATCH / f"{n}.q2.json")
        rec.update(cpp_pass=c.get("pass"), numpy_pass=q.get("pass"), agree=run.strip(c) == run.strip(q),
                   numpy_seconds=qt, cpp_seconds=ct)
        if rec["sha_match"] and rec["agree"] and ce == 0 and qe == 0 and c.get("pass") and q.get("pass"):
            rec["status"] = "PASS"
    except Exception as e:
        rec["error"] = f"{type(e).__name__}: {e}"
    finally:
        packed.unlink(missing_ok=True)
        rec["seconds"] = round(time.monotonic() - t0, 1)
        with log.open("a") as f:
            f.write(json.dumps(rec) + "\n")
        print(n, rec["status"], rec.get("error", ""), rec["seconds"], flush=True)
