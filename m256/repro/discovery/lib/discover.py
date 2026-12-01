#!/usr/bin/env python3
"""Discovery driver (runs inside the input sandbox; see sandbox.py).

Target-only mode (level iv):   discover.py --run DIR --orders N [N ...]
    The only per-order input is N.  For each N the fixed portfolio below is tried in order,
    each family with its documented bounds and wall-clock budget; candidates are written to
    DIR/cands/N.json (a list, in the order found) and every attempt to DIR/attempts.jsonl.

Guided mode (level iii):        discover.py --run DIR --orders N --guided JSON
    JSON fixes the family and some of its parameters (supplied by a human from the archive's
    narrative, e.g. {"family":"cyclo_cpp","scheme":[[947,22]],"trials":4096}).  Recorded with
    level "guided" and the exact guidance.

Portfolio (target-only), per order, in this fixed order (first family with a candidate wins;
patch keeps up to 4 alternatives because a t=8 corner may be missing):
  1. cyclo       single-group GS, every orbit scheme on Z_L with <= 13 categories (numpy MITM)
  2. bordered    four-row bordered GS on Z_(L-1), schemes <= 18 categories (numpy MITM)
  3. multigroup  GS, local schemes of size <= min(L, 12000): primes <= 11 categories,
                 two-prime CRT products <= 9 categories; quadruple cap 400k per scheme
  4. patch       rank-2/4/8 one-step inflation of Paley seeds (p <= N/t), then two-step chains
                 (t in {4,8}, p <= 4609)
  5. cyclo_cpp   single-group schemes with <= 23 categories through archived filtered.cpp
                 (fixed RNG seed 256041), --cpp-trials trials per scheme
  6. conference  weighted conference inflation, p=65, t=32, seed from q=s-1 (Rounds 9/10)
  7. octonion    eight-generator symmetric inflation of Paley seeds, t in {8,4} (Round 7)
  8. lex         single-generator lexicographic inflation; seeds Paley or cyclo GS found here (R12)
  9. amicable    amicable weighing-pair inflation, t=16, p=129, Paley seed (Round 12)
  10. complex    fourth-root inflation of a conference seed, t=16, p=65 (Round 11)
  11. weighted   weighted direct inflation with arbitrary seed corner, t=16 (Round 10)
  12. quaternion quaternion product T(x)W(y) GS on Z_p x Z_q (Round 3)
(The first campaign run T1 used families 1-5; run T2 continued with 6-12 on the orders T1
left unresolved, which is the same per-order sequence.)
No file under kit256/, m256/work/, addendum256/ or any certificate can be opened (sandbox).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import sandbox  # noqa: E402


def code_hash():
    h = hashlib.sha256()
    for p in sorted(list(HERE.glob("*.py")) + list((HERE.parent / "archived").glob("*.*"))):
        h.update(p.name.encode()); h.update(p.read_bytes())
    return h.hexdigest()[:16]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", type=Path, required=True)
    ap.add_argument("--orders", type=int, nargs="+", required=True)
    ap.add_argument("--guided", type=str, default=None)
    ap.add_argument("--families", default="cyclo,bordered,multigroup,patch,cyclo_cpp,conference,octonion,lex,amicable,complex,weighted,quaternion")
    ap.add_argument("--budget-cyclo", type=float, default=120)
    ap.add_argument("--budget-multigroup", type=float, default=1800)
    ap.add_argument("--budget-patch", type=float, default=300)
    ap.add_argument("--budget-cpp", type=float, default=1200)
    ap.add_argument("--cpp-trials", type=int, default=256)
    ap.add_argument("--max-patch-cands", type=int, default=4)
    a = ap.parse_args()
    run = a.run.resolve()
    chash = code_hash()          # hash our own code before the sandbox (reads only lib/archived code)
    sandbox.install(run)
    (run / "cands").mkdir(exist_ok=True)
    log = lambda *x: print(*x, flush=True)  # noqa: E731

    import fam_cyclo, fam_multigroup, fam_patch  # noqa: E401
    catalog = fam_multigroup.Catalog(log=log)
    fams = a.families.split(",")
    guided = json.loads(a.guided) if a.guided else None

    def record(n, fam, t0, outcome, extra=None, budget=None):
        rec = dict(order=n, family=fam, level="guided" if guided else "target-only", guidance=guided,
                   code_hash=chash, budget_s=budget, wall_s=round(time.monotonic() - t0, 2), outcome=outcome,
                   argv=sys.argv[1:], time=time.strftime("%Y-%m-%dT%H:%M:%S"))
        if extra:
            rec.update(extra)
        with (run / "attempts.jsonl").open("a") as f:
            f.write(json.dumps(rec) + "\n")
        log(json.dumps({k: rec[k] for k in ("order", "family", "outcome", "wall_s")}))

    for n in a.orders:
        cands = []
        if guided:
            fam = guided["family"]
            t0 = time.monotonic()
            res = run_guided(n, guided, catalog, log)
            ok = [c for c in res if c.get("result", 1) is not None]
            record(n, fam, t0, "CANDIDATE" if ok else "UNRESOLVED", dict(detail=res[-1:] if not ok else None))
            cands += ok
        else:
            for fam in fams:
                t0 = time.monotonic()
                if fam == "cyclo":
                    r = fam_cyclo.discover(n, a.budget_cyclo, log=log)
                    got = [r] if r and r.get("masks") else []
                    record(n, fam, t0, "CANDIDATE" if got else "UNRESOLVED",
                           dict(bounds="schemes <= 13 categories, pairs <= 12e6", tried=r.get("tried") if r else None),
                           a.budget_cyclo)
                elif fam == "bordered":
                    r = fam_cyclo.discover_border(n, a.budget_cyclo, log=log)
                    got = [r] if r and r.get("masks") else []
                    record(n, fam, t0, "CANDIDATE" if got else "UNRESOLVED",
                           dict(bounds="schemes on Z_(n/4-1) <= 18 categories, pairs <= 12e6",
                                tried=r.get("tried") if r else None), a.budget_cyclo)
                elif fam == "multigroup":
                    r = fam_multigroup.discover(n, a.budget_multigroup, catalog, max_m=min(n // 4, 12000), log=log)
                    got = [r] if r and r.get("groups") else []
                    record(n, fam, t0, "CANDIDATE" if got else "UNRESOLVED",
                           dict(bounds="prime schemes <=11 cats, CRT products <=9 cats, m<=min(L,12000), quad cap 4e5",
                                stats={k: r.get(k) for k in ("schemes_scanned", "schemes_total", "timed_out")} if r else None),
                           a.budget_multigroup)
                elif fam == "patch":
                    got = []
                    for c in fam_patch.discover(n, a.budget_patch, log=log):
                        got.append(c)
                        if len(got) >= a.max_patch_cands or (c["steps"][0]["t"] <= 4 and len(c["steps"]) == 1):
                            break
                    record(n, fam, t0, "CANDIDATE" if got else "UNRESOLVED",
                           dict(bounds="t in {2,4,8}, p=1 mod 128 <= N/t; chains t in {4,8}, p<=4609", ncand=len(got)),
                           a.budget_patch)
                elif fam in ("conference", "octonion"):
                    import fam_later
                    fn = fam_later.discover_conference if fam == "conference" else fam_later.discover_octonion
                    r = fn(n, a.budget_patch, log=log)
                    got = [r] if r and r.get("cert") else []
                    record(n, fam, t0, "CANDIDATE" if got else ("NOT_APPLICABLE" if r is None else "UNRESOLVED"),
                           dict(bounds="conference: p=65,t=32, q=s-1 prime=1 mod 4 or 125, find_corner<=3000 + CSP (s<=128)"
                                if fam == "conference" else "octonion: t in {8,4}, p=1 mod 128 <= N/t, <=100 symmetric words",
                                info=(r or {}).get("info")), a.budget_patch)
                elif fam in ("lex", "amicable"):
                    import fam_lex
                    fn = fam_lex.discover_lex if fam == "lex" else fam_lex.discover_amicable
                    r = fn(n, a.budget_patch, log=log)
                    got = [r] if r and r.get("corner") else []
                    record(n, fam, t0, "CANDIDATE" if got else ("NOT_APPLICABLE" if r is None else "UNRESOLVED"),
                           dict(bounds="lex: p=ab=1 mod 256 (a,b=3 mod 4), conference Q of order q+1, q in "
                                "{3,5,7,9,11,13,17,19,23}, seed Paley or cyclo GS (<=13 cats), corner() tries<=30000"
                                if fam == "lex" else "amicable: t=16, p=129, Paley seed, A0 from amicable.search, corner()<=10000",
                                info=(r or {}).get("info") or (r or {}).get("tried")), a.budget_patch)
                elif fam == "complex":
                    import fam_later
                    r = fam_later.discover_complex(n, a.budget_patch, run_dir=run, log=log)
                    got = [r] if r and r.get("cert") else []
                    record(n, fam, t0, "CANDIDATE" if got else ("NOT_APPLICABLE" if r is None else "UNRESOLVED"),
                           dict(bounds="complex: t=16, p=65, s=N/2-1024 == 118 mod 128, q=s-1 prime, coefficient CSP "
                                "(<=2e6 nodes), corner DFS (<=2e5 nodes)", info=(r or {}).get("info")), a.budget_patch)
                elif fam in ("weighted", "quaternion"):
                    import fam_later
                    fn = fam_later.discover_weighted if fam == "weighted" else fam_later.discover_quat
                    r = fn(n, a.budget_patch, log=log)
                    got = [r] if r and (r.get("cert") or r.get("T")) else []
                    record(n, fam, t0, "CANDIDATE" if got else ("NOT_APPLICABLE" if r is None else "UNRESOLVED"),
                           dict(bounds="weighted: Paley II seed, t=16, p prime=1 mod 128, e<=4 symmetric, 8 terms MITM, "
                                "search() tries<=10000" if fam == "weighted" else "quaternion: L=pq coprime, p<=63, q prime, "
                                "e<=5, 9 projection directions, target_t budget 20000", tried=(r or {}).get("tried")),
                           a.budget_patch)
                elif fam == "cyclo_cpp":
                    r = fam_cyclo.discover(n, a.budget_cpp, max_cat=0, cpp_trials=a.cpp_trials, log=log)
                    got = [r] if r and r.get("masks") else []
                    record(n, fam, t0, "CANDIDATE" if got else "UNRESOLVED",
                           dict(bounds=f"schemes 14..23 cats, filtered.cpp trials={a.cpp_trials}",
                                tried=r.get("tried") if r else None), a.budget_cpp)
                else:
                    raise SystemExit(f"unknown family {fam}")
                for c in got:
                    c["discovery"] = dict(level="target-only", family_slot=fam, code_hash=chash)
                cands += got
                if got and fam != "patch":
                    break
                if got and fam == "patch" and any(c["steps"][0]["t"] <= 4 and len(c["steps"]) == 1 for c in got):
                    break
        if cands:
            prev = run / "cands" / f"{n}.json"
            old = json.loads(prev.read_text()) if prev.exists() else []
            prev.write_text(json.dumps(old + cands, indent=1))


def run_guided(n, g, catalog, log):
    import fam_cyclo, fam_multigroup, fam_patch, fam_later  # noqa: E401
    fam = g["family"]
    from groups import words, exact_check, ncat
    if fam in ("cyclo", "cyclo_cpp"):
        sch = tuple(tuple(x) for x in g["scheme"])
        if fam == "cyclo":
            ms, S = fam_cyclo.search_scheme(sch, g.get("max_pairs", 12_000_000))
            how = "numpy-mitm"
        else:
            ms, S = fam_cyclo.run_filtered(sch, g.get("trials", 256), g.get("timeout", 3600))
            how = f"filtered.cpp trials={g.get('trials', 256)}"
        if not ms:
            return [dict(result=None, scheme=g["scheme"], method=how, info=str(S)[-300:])]
        vals = exact_check(words(sch, ms), 256, expect=0)
        return [dict(order=n, family="cyclotomic GS", scheme=[list(x) for x in sch], masks=ms,
                     nonzero_correlations=vals, method=how, discovery=dict(level="guided", guidance=g))]
    if fam == "multigroup":
        r = fam_multigroup.discover(n, g.get("budget", 3600), catalog, max_cat=g.get("max_cat", 9),
                                    max_m=g.get("max_m", min(n // 4, 12000)), quad_cap=g.get("quad_cap", 400_000),
                                    max_cat_prime=g.get("max_cat_prime", 11), log=log)
        if r.get("groups"):
            r["discovery"] = dict(level="guided", guidance=g)
            return [r]
        return [dict(result=None, **{k: v for k, v in r.items() if k != "result"})]
    if fam == "patch":
        out = []
        for c in fam_patch.discover(n, g.get("budget", 600), chains=g.get("chains", True), log=log):
            st = c["steps"]
            if "t" in g and st[0]["t"] != g["t"]:
                continue
            if "steps" in g and len(st) != g["steps"]:
                continue
            c["discovery"] = dict(level="guided", guidance=g)
            out.append(c)
            if len(out) >= g.get("max_cands", 6):
                break
        return out or [dict(result=None)]
    return fam_later.guided(n, g, log)


if __name__ == "__main__":
    main()
