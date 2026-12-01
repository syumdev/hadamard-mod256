#!/usr/bin/env python3
"""Collect the fresh rediscovery campaign into results.jsonl, summary.json and the per-family
order tables.  Reads only FRESH run output (discovery/runs/*) plus inventory.csv.

Level of an order (highest reached, each requiring a full mhcheck PASS of a fresh candidate):
  iv  target-only rediscovery (discover.py without --guided)
  iii guided rediscovery (discover.py --guided ...)
  ii  reconstruction from the archived certificate only (done for all 151 in m256/reports)
"""
from __future__ import annotations

import csv
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
DISC = HERE / "discovery"
RUNS = DISC / "runs"

DOC = {
    "quadratic-character quadruple": "quadratic-character-quadruple.md",
    "product-character quadruple": "product-character-quadruple.md",
    "multigroup GS": "multigroup-gs.md",
    "bordered GS": "bordered-gs.md",
    "quaternion product + GS": "quaternion-product-gs.md",
    "character quadruple + GS": "higher-index-character-gs.md",
    "product-character quadruple + GS": "product-character-gs.md",
    "rank-2/4 inflation": "rank-2-4-inflation.md",
    "dyadic rank-8 inflation": "dyadic-rank-8-inflation.md",
    "iterated inflation": "iterated-inflation.md",
    "octonion inflation": "octonion-inflation.md",
    "conference inflation": "weighted-conference-inflation.md",
    "weighted arbitrary-corner inflation": "weighted-arbitrary-corner-inflation.md",
    "complex inflation": "complex-inflation.md",
    "lexicographic / amicable inflation": "lexicographic-amicable-inflation.md",
}


def sha(p: Path):
    return hashlib.sha256(p.read_bytes()).hexdigest()[:16]


def main():
    inv = {int(r["order"]): r for r in csv.DictReader((HERE / "inventory.csv").open())}
    lines = []
    attempts = defaultdict(list)
    verifs = defaultdict(list)
    for run in sorted(p for p in RUNS.iterdir() if p.is_dir()):
        a = run / "attempts.jsonl"
        if a.exists():
            for l in a.open():
                r = json.loads(l); r["kind"] = "discovery_attempt"; r["run"] = run.name
                r["program"] = "m256/repro/discovery/lib/discover.py"
                r["command"] = "python3 lib/discover.py " + " ".join(r.get("argv", [])[:4]) + " ..."
                r.pop("argv", None)
                lines.append(r); attempts[r["order"]].append(r)
        v = run / "verify.jsonl"
        if v.exists():
            for l in v.open():
                r = json.loads(l); r["run"] = run.name
                lines.append(r); verifs[r["order"]].append(r)
    with (DISC / "results.jsonl").open("w") as f:
        for r in lines:
            f.write(json.dumps(r) + "\n")

    per = {}
    for n, row in sorted(inv.items()):
        best = None
        for v in verifs.get(n, []):
            if v.get("status") != "PASS":
                continue
            lvl = (v.get("discovery") or {}).get("level")
            lv = "iv" if lvl == "target-only" else "iii"
            if best is None or (lv == "iv" and best[0] != "iv"):
                best = (lv, v)
        if best:
            lv, v = best
            per[n] = dict(order=n, level=lv, archive_family=row["construction"], round=row["round"],
                          fresh_family=v["family"], comparison=v.get("comparison"), run=v["run"],
                          rows_gcd=v.get("rows_gcd"), columns_gcd=v.get("columns_gcd"),
                          pairs=v.get("rows_pairs"), sha256_packed_rows=v.get("sha256_packed_rows"),
                          guidance=(v.get("discovery") or {}).get("guidance"))
        else:
            tried = [dict(run=a["run"], family=a["family"], outcome=a["outcome"], wall_s=a["wall_s"],
                          budget_s=a.get("budget_s"), bounds=a.get("bounds")) for a in attempts.get(n, [])]
            fails = [dict(run=v["run"], family=v.get("family"), status=v.get("status"), error=v.get("error"))
                     for v in verifs.get(n, [])]
            has_cand = any(a["outcome"] == "CANDIDATE" for a in attempts.get(n, []))
            st = ("CANDIDATE FOUND, full mhcheck verification not yet completed (not counted)" if has_cand and not fails
                  else "UNRESOLVED (not rediscovered within the recorded bounds; not a nonexistence claim)")
            per[n] = dict(order=n, level="ii", archive_family=row["construction"], round=row["round"],
                          status=st,
                          attempts=tried, failed_verifications=fails)
    counts = Counter(p["level"] for p in per.values())
    fam = defaultdict(Counter)
    for p in per.values():
        fam[p["archive_family"]][p["level"]] += 1
    fresh = defaultdict(Counter)
    for p in per.values():
        if p["level"] != "ii":
            fresh[p["fresh_family"]][p["level"]] += 1
    comp = Counter(p.get("comparison") for p in per.values() if p["level"] != "ii")
    summary = dict(
        total_orders=len(per),
        level_i_certificate_verification=len(per), level_ii_reconstruction=len(per),
        level_iii_guided_only=counts.get("iii", 0), level_iv_target_only=counts.get("iv", 0),
        rediscovered_total=counts.get("iii", 0) + counts.get("iv", 0),
        not_rediscovered=sorted(n for n, p in per.items() if p["level"] == "ii" and p["status"].startswith("UNRESOLVED")),
        candidate_pending_verification=sorted(n for n, p in per.items() if p["level"] == "ii" and p["status"].startswith("CANDIDATE")),
        comparison_with_archive=dict(comp),
        per_archive_family={k: dict(v) for k, v in sorted(fam.items())},
        per_fresh_family={k: dict(v) for k, v in sorted(fresh.items())},
        note=("Levels are cumulative: every order has (i) and (ii) from m256/reports/witnesses; iii/iv require a "
              "fresh candidate that was reconstructed and passed mhcheck (cpp+numpy, rows+columns, mod 256). "
              "'level_iii_guided_only' counts orders whose best fresh pass was guided."),
        code_hashes={p.name: sha(p) for p in sorted((DISC / "lib").glob("*.py"))},
    )
    (HERE / "summary.json").write_text(json.dumps(summary, indent=1))
    (HERE / "per_order.json").write_text(json.dumps(per, indent=1))

    # family doc tables
    for label, fn in DOC.items():
        f = HERE / "families" / fn
        if not f.exists():
            continue
        rows = [p for p in per.values() if p["archive_family"] == label]
        tab = ["| order | round | level | fresh family that rediscovered it | vs archive | gcd rows/cols | run |",
               "|---:|---:|:---:|---|---|---|---|"]
        for p in sorted(rows, key=lambda p: p["order"]):
            if p["level"] == "ii":
                tab.append(f"| {p['order']} | {p['round']} | ii | {p['status'].split(' (')[0].split(',')[0]} (see per_order.json) | - | - | - |")
            else:
                tab.append(f"| {p['order']} | {p['round']} | {p['level']} | {p['fresh_family']} | {p['comparison']} | "
                           f"{p['rows_gcd']}/{p['columns_gcd']} | {p['run']} |")
        c = Counter(p["level"] for p in rows)
        tab.append("")
        tab.append(f"Counts: {len(rows)} orders; level iv {c.get('iv', 0)}, level iii {c.get('iii', 0)}, "
                   f"not rediscovered (level ii only) {c.get('ii', 0)}.  Generated by make_summary.py.")
        text = f.read_text()
        start = "<!-- ORDERS-TABLE -->"
        end = "<!-- /ORDERS-TABLE -->"
        if start in text:
            pre = text.split(start)[0]
            post = text.split(end)[1] if end in text else text.split(start, 1)[1]
            f.write_text(pre + start + "\n" + "\n".join(tab) + "\n" + end + post)
    print(json.dumps({k: summary[k] for k in ("level_iv_target_only", "level_iii_guided_only", "rediscovered_total",
                                               "not_rediscovered", "comparison_with_archive")}, indent=1))


if __name__ == "__main__":
    main()
