#!/usr/bin/env python3
"""Merge results*.jsonl into summary.json (latest record per order wins)."""
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
RECENT = [668, 716, 892, 1132, 1244, 1388, 1676, 1772, 1916]
rows = list(csv.DictReader((HERE.parent / "work" / "base_certificate_index.csv").open()))
cl = {int(r["order"]): r["construction"] for r in rows if r["classification"] == "classical existence"}
latest = {}
for f in [HERE / "results.jsonl", HERE / "results_cw.jsonl"]:
    for l in f.open():
        r = json.loads(l)
        if r["order"] in cl and (r["order"] not in latest or latest[r["order"]]["status"] != "PASS"):
            latest[r["order"]] = r
second = set()
if (HERE / "results_numpy.jsonl").exists():
    second = {json.loads(l)["order"] for l in (HERE / "results_numpy.jsonl").open() if json.loads(l)["status"] == "PASS"}
for n in second:
    if n in latest and latest[n]["status"] == "PASS":
        latest[n] = dict(latest[n], engines=["cpp", "numpy"], numpy_second_pass=True)
both = sorted(n for n, r in latest.items() if r["status"] == "PASS" and r.get("engines") == ["cpp", "numpy"])
cpp_only = sorted(n for n, r in latest.items() if r["status"] == "PASS" and r.get("engines") == ["cpp"])
unres = {n: (latest[n].get("error") or "failed check") if n in latest else "not attempted" for n in sorted(cl)
         if n not in both and n not in cpp_only}
gsw = sorted(int(p.stem) for p in (HERE / "gs_words").glob("*.json"))
meth = {}
for n, r in latest.items():
    if r["status"] == "PASS":
        meth.setdefault(r["recipe"]["method"] if "recipe" in r else r["method"], []).append(n)
summary = {
    "classical_orders": len(cl),
    "verified_exact_both_engines": len(both),
    "verified_exact_cpp_only": len(cpp_only),
    "unresolved": len(unres),
    "unresolved_orders_with_reason": {str(k): v for k, v in unres.items()},
    "cpp_only_orders": cpp_only,
    "by_method": {k: len(v) for k, v in meth.items()},
    "paley_orders": sorted(meth.get("paley", [])),
    "orders_with_gs_words": gsw,
    "orders_without_gs_words_non_paley": sorted(n for n in cl if n not in gsw and n not in meth.get("paley", [])),
    "recent_announcement_math74": {str(n): {"status": latest.get(n, {}).get("status", "UNRESOLVED"),
                                            "engines": latest.get(n, {}).get("engines"),
                                            "png_sha256": latest.get(n, {}).get("png_sha256"),
                                            "sha256_packed_rows": latest.get(n, {}).get("sha256_packed_rows"),
                                            "gs_words": n in gsw} for n in RECENT},
}
(HERE / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
print({k: v for k, v in summary.items() if not isinstance(v, (list, dict))})
print("unresolved:", summary["unresolved_orders_with_reason"])
