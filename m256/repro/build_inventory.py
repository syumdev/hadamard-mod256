#!/usr/bin/env python3
"""Build m256/repro/inventory.csv: one row per modular base order (151 = 24 initial + 127 later).

Reads (documentation only, never fed to discovery): m256/work/base_certificate_index.csv, the
per-round certificate files in m256/work (for compact parameter summaries), and the 2026
direct-check campaign m256/reports/witnesses/results.jsonl.  The per-family archive metadata
(discovery scripts, runnability, dependencies, missing pieces, seeds, bounds, local checks) is
curated by hand from the round READMEs and scripts and is listed in FAMILY below.
"""
from __future__ import annotations

import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE.parent / "work"
RES = HERE.parent / "reports" / "witnesses" / "results.jsonl"

# (round, construction) -> metadata.  "runnable" refers to the archived discovery code as shipped.
FAMILY = {
    ("0", "quadratic-character quadruple"): dict(
        scripts="initial/skew_core_reduction.py:character_witness (closed-form a,b<=4 enumeration); driver initial/mod256_final_audit.py",
        runnable="yes (driver also replays the whole initial ledger)",
        deps="mod256_reduction.py, mod256_witnesses.py, universal_mod64_audit.py (all present); NumPy",
        missing="none",
        seed="deterministic (no RNG)", bounds="a+b<=4 copies of Legendre/K words, L prime == 3 mod 4",
        local="exact_corr(): every nonzero cyclic shift, big-int popcount, mod 256"),
    ("0", "product-character quadruple"): dict(
        scripts="initial/product_character_search.py:search(p,q,256) driven by initial/mod256_extended_products.py",
        runnable="yes (driver needs mod256_reduction.ledger and skew_core_reduction.UNKNOWN, present)",
        deps="NumPy, SymPy",
        missing="none",
        seed="deterministic", bounds="L=pq two distinct primes, 9-category quadratic x quadratic masks, zero bit fixed, exhaustive pair MITM",
        local="SAT check on every group shift in search(); exact_corr() in mod256_final_audit.py"),
    ("1", "multigroup GS"): dict(
        scripts="NONE in archive (README: orbit-mask enumeration, pair matching, additive reachability; Round 2 README: 'the earlier catalogs and original full search executables are external to this package')",
        runnable="no discovery driver",
        deps="r1/mod256_research/verify.py (verifier only)",
        missing="standalone discovery driver and its local-signature catalogs for all 54 certificates",
        seed="n/a", bounds="not recorded beyond 'some large scans were cut off by execution limits'",
        local="verify.py check(): every nonzero local shift, cross-group commutativity and Gram congruences mod 256"),
    ("2", "bordered GS"): dict(
        scripts="r2/mod256_round2/borderparts.py (input generator) + border_fast.cpp (MITM)",
        runnable="partially: borderparts.py reads prior_remaining_orders.json (target ledger) and imports coresearch.py/coupled.py; border_fast.cpp needs <bits/stdc++.h> (GCC); README: 18-category run interrupted",
        deps="coresearch.py, coupled.py; C++17",
        missing="none for these two (search not exhaustive)",
        seed="deterministic", bounds="<=14 categories complete; <=18 categories interrupted after finding 8396 and 19148",
        local="verify_border.py check(): row sums (2,0,0,0), all shifts == -4 mod 256"),
    ("3", "quaternion product + GS"): dict(
        scripts="10132: r3/target_t.cpp ('./target_t 17 1 0 1 20000', rng seed 256) for T17; W149 'orbit-mask search' (which script is not stated; fastdirect.cpp/all_words.cpp are the candidates). 45548: T59 from published Turyn sequences (SageMath t_sequences.py), W193 explicit",
        runnable="target_t.cpp yes (needs <bits/stdc++.h>); W149 search driver not identified",
        deps="SymPy, NumPy; SageMath data for T59 (external, published classical sequence data)",
        missing="explicit driver that produced W149 masks (2,14,0,14); T59 is imported published data, not searched",
        seed="target_t rng 256", bounds="target_t budget 20000 trials x 20000 steps",
        local="r3 verify.py: one-hot/binary, scalar+quaternion compatibility, every cyclic shift, histogram"),
    ("4", "character quadruple + GS"): dict(
        scripts="r4/rotational_parts.py + rotational_search.cpp (index 14); 9692 from high_index_parts.py + high_index.cpp (interrupted run)",
        runnable="yes with a target list (parts scripts read prior_remaining_orders.json); C++ needs <bits/stdc++.h>",
        deps="SymPy, NumPy, C++17",
        missing="none",
        seed="first-word orbit sample of 256 representatives (deterministic)", bounds="index 14 complete for the sampled orbits; index 15 run interrupted",
        local="r4 verify.py: masks -> words, all nonzero shifts mod 256, row sums, histogram"),
    ("5", "character quadruple + GS"): dict(
        scripts="r5/parts.py + filtered.cpp (hierarchical prefix matching) and rotational_search.cpp; certify.py",
        runnable="yes with a target list (parts.py reads prior_remaining_orders.json); C++ needs <bits/stdc++.h>",
        deps="SymPy, NumPy, C++17",
        missing="none",
        seed="filtered.cpp mt19937(256041); 2287 succeeded at trial 3253 with 4096 trials", bounds="e<=22, d<=16 shift classes, 8e6 pairs per prefix, trials 192 or 4096",
        local="r5 verify.py: all nonzero shifts mod 256, row sums, histogram"),
    ("6", "rank-2/4 inflation"): dict(
        scripts="r6/patch_search.py",
        runnable="yes with a target list (reads prior_remaining_orders.json, writes patch_catalog.json/patch_candidates.json)",
        deps="NumPy, SymPy",
        missing="none",
        seed="deterministic", bounds="p=1 mod 128 up to max(order)/2, t in {2,4}, Paley I/II seeds (prime q)",
        local="r6 verify.py words(): sums, every actual product-group shift; Paley seed checks; seed_corner search"),
    ("6", "dyadic rank-8 inflation"): dict(
        scripts="r6/dyadic_search.py",
        runnable="no as shipped: reads closure_certificates.json, patch_candidates.json (earlier outputs) and writes dyadic catalog/candidates",
        deps="r6 verify.py, dyadic_verify.py",
        missing="none (but depends on earlier-stage output files)",
        seed="deterministic", bounds="h power of two; t>8 candidates not certified (corners)",
        local="dyadic_verify.patch(): sums, symmetry, every shift (weights h,h-1,1); explicit H8 seed corner"),
    ("6", "iterated inflation"): dict(
        scripts="r6/closure.py (chains of patches) + verify_chains.py (chains 6332/12476 hard-coded in main())",
        runnable="no as shipped: closure.py reads patch_catalog.json/patch_candidates.json; the two dyadic chains are added by hand in verify_chains.main()",
        deps="r6 verify.py, dyadic_verify.py",
        missing="driver for the dyadic chains 6332, 12476 (constructed by hand in verify_chains.py)",
        seed="deterministic", bounds="two-step chains",
        local="verify_chains.py: each step's local conditions, local corner equivalence, seed corner"),
    ("7", "product-character quadruple + GS"): dict(
        scripts="r7/direct_parts.py + direct.cpp (== r5 filtered.cpp)",
        runnable="no as shipped: direct_parts.py exec()s search_refined.py, which reads prior_remaining_orders.json",
        deps="search_refined.py, SymPy, NumPy, C++17",
        missing="none",
        seed="mt19937(256041)", bounds="k=(e+1)(f+1) in 10..22 categories, e<=10, f<=14, <=16 shift classes",
        local="r7 verify_direct.py: all shifts mod 256"),
    ("7", "octonion inflation"): dict(
        scripts="r7/oct_search.py",
        runnable="yes with a target list (exec()s patch_search_base.py, reads prior_remaining_orders.json)",
        deps="patch_search_base.py, NumPy, SymPy",
        missing="none",
        seed="deterministic", bounds="t in {4,8}, p=1 mod 128 up to max/4, <=100 symmetric words",
        local="oct_verify.validate(): sums, symmetry, every product-group shift, explicit octonion seed corner"),
    ("9", "conference inflation"): dict(
        scripts="r9/weighted_conference.py --search",
        runnable="yes (self-contained; the search path reads no file)",
        deps="NumPy, SymPy",
        missing="none",
        seed="find_corner rng default_rng(256)", bounds="p=65, t=32, tries 3000",
        local="weighted_conference.verify(): every local shift Gram mod 128, seed sign support, parity"),
    ("10", "conference inflation"): dict(
        scripts="r10/corner.cpp (CSP) fed with corner_input.txt",
        runnable="partially: corner.cpp runs, but the generator of corner_input.txt is not in the archive (input is derivable from the seed conference matrix and the sparse pattern B)",
        deps="r10 verify_4348.py",
        missing="generator script for corner_input.txt",
        seed="corner.cpp mt19937(123) tie-breaking", bounds="DFS with forward checking (36 nodes logged)",
        local="verify_4348.verify(): 65*32*32 local Gram checks"),
    ("10", "weighted arbitrary-corner inflation"): dict(
        scripts="r10/verify_direct_weighted.py --search (corner only); the eight weighted terms come from direct_weighted.py",
        runnable="no for the terms: direct_weighted.py, search_small.py, extend.py import round8/search.py and round7/verify.py and need SciPy MILP",
        deps="SciPy, round8/search.py (MISSING), round7/verify.py",
        missing="round8/search.py (not in the consolidated archive); weighted_direct_candidates.json is an output of the missing pipeline",
        seed="corner rng default_rng(20428), success at attempt 81", bounds="corner tries 10000",
        local="verify_direct_weighted.verify(): 295168 local Gram entries each orientation"),
    ("11", "complex inflation"): dict(
        scripts="r11/coefficient_csp.cpp < coeff_input.txt (coefficients); verify_236.py --search (seed embedding DFS)",
        runnable="partially: the generator of coeff_input.txt is not in the archive (input is derivable from the README coefficient formulas); verify_236.py --search runs",
        deps="NumPy, SymPy, C++17 (<bits/stdc++.h>)",
        missing="generator script for coeff_input.txt",
        seed="deterministic DFS", bounds="CSP <=2e6 nodes; corner DFS <=2e5 nodes",
        local="verify_236.run(): phase admissibility, seed sign embedding, parity, every local shift Gram both orientations"),
    ("12", "lexicographic / amicable inflation"): dict(
        scripts="r12/solve5884.py, solve7388.py, solve.py (corner search without --replay); amicable.py (A0,B0), search12.py (order-12 conference); seedparts.py + filtered.cpp (1244 seed)",
        runnable="yes, but solve5884.py/solve7388.py hard-code the seed masks (0,152,222,1718)/(200,1982,360,188) and read amicable12.json; solve.py reads amicable.json",
        deps="base.py, NumPy, SymPy",
        missing="the 764 seed's masks were 'recovered from Round 3's independent orbit-mask search' (no driver identified)",
        seed="corner rng default_rng(256); amicable12 rng 256", bounds="corner tries 30000 (5884/7388), 10000 (7628)",
        local="solve*.build(): binary/constant checks, every local shift Gram in both orientations"),
}


def summary(n, row):
    """Compact parameter summary from the archived certificate (documentation only)."""
    k = row["round"] or "0"; f = WORK / row["certificate_or_reference"]
    try:
        if k == "0":
            if f.suffix == ".json":
                p, q, ms = json.loads(f.read_text())[str(n)]
                return f"F_{p} x F_{q} quadratic classes, masks {ms}"
            return f"L={n//4} prime, Legendre/K words"
        d = json.loads(f.read_text())
        if k == "1":
            return "; ".join(f"{g['m']}x{g['count']} {g['desc']}" for g in d[str(n)])
        if k in ("4", "5"):
            r = next(r for r in d if r["order"] == n); return f"p={r['p']} e={r['e']} g={r['primitive_root']}"
        if k == "7" and f.name == "direct_certificates.json":
            r = next(r for r in d if r["N"] == n); return f"F_{r['a']}(e={r['e']}) x F_{r['b']}(f={r['f']})"
        if k == "3":
            r = d[str(n)]; T = json.loads(r["T"]) if isinstance(r["T"], str) else r["T"]
            W = json.loads(r["W"]) if isinstance(r["W"], str) else r["W"]
            return f"T length {len(T)} x W length {len(W)}; source: {r.get('source', '')}"
        if k == "12":
            return {5884: "s=764 (GS F_191 e=10) t=10 (a,b)=(19,27) p=513 Q=conference(10)",
                    7388: "s=1244 (GS F_311 e=10) t=12 (a,b)=(27,19) p=513 Q=skew conference(12)",
                    7628: "s=5580 Paley II q=2789, t=16, p=129=3*43, amicable A0,B0 order 8"}[n]
        if k == "10" and f.name != "weighted_certificates.json":
            return f"s={d.get('s')} t={d.get('t')} p={d.get('p')} e={d.get('es')} terms={d.get('terms')}"
        r = d.get(str(n)) if isinstance(d, dict) else None
        if not r:
            return ""
        keys = [x for x in ("s", "seed", "t", "p", "a", "b", "desc") if x in r]
        if "steps" in r:
            return f"s={r['s']} seed={r['seed']} steps=" + ",".join(f"t{st['t']}p{st['p']}" for st in r["steps"])
        return " ".join(f"{x}={r[x]}" for x in keys)
    except Exception as e:  # noqa: BLE001
        return f"(summary unavailable: {type(e).__name__})"


def main():
    rows = [r for r in csv.DictReader((WORK / "base_certificate_index.csv").open()) if r["classification"] != "classical existence"]
    res = {json.loads(l)["order"]: json.loads(l) for l in RES.open()}
    out = []
    for r in sorted(rows, key=lambda r: int(r["order"])):
        n = int(r["order"]); k = r["round"] or "0"
        meta = FAMILY[(k, r["construction"])]
        d = res.get(n, {})
        out.append(dict(order=n, residue=r["residue"], classification=r["classification"], round=k,
                        construction=r["construction"], certificate=r["certificate_or_reference"],
                        cert_parameters=summary(n, r), archived_discovery_scripts=meta["scripts"],
                        discovery_runnable_as_shipped=meta["runnable"], dependencies=meta["deps"],
                        missing_sources=meta["missing"], archived_seed_or_rng=meta["seed"], archived_bounds=meta["bounds"],
                        archive_local_checks=meta["local"],
                        final_direct_check_2026=(f"{d.get('status')} mhcheck cpp+numpy rows/cols gcd {d.get('rows_gcd')}/"
                                                 f"{d.get('columns_gcd')} pairs {d.get('rows_pairs')} (m256/reports/witnesses)")))
    with (HERE / "inventory.csv").open("w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(out[0]))
        w.writeheader(); w.writerows(out)
    print(len(out), "rows;", sum(o["classification"] == "initial modular" for o in out), "initial")


if __name__ == "__main__":
    main()
