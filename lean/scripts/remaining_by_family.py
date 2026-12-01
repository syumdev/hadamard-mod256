"""Write data/remaining_by_family.json: the base orders in Hadamard256.remainingOrders4 (the
hypothesis of universal256_of_remaining4), grouped by family.  Re-run after gen_classical_gs.py."""
import csv, json, os, re
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
s = open(os.path.join(ROOT, "Paley", "Instances.lean")).read()
pal = set()
for m in re.finditer(r"def paleyChunk\d+ : List ℕ := \[([^\]]*)\]", s):
    pal |= {int(x) for x in m.group(1).split(",") if x.strip()}
idx = list(csv.DictReader(open(os.path.join(ROOT, "..", "m256", "work", "base_certificate_index.csv"))))
gs = {int(f[:-5]) for f in os.listdir(os.path.join(ROOT, "data", "words"))}
cdir = os.path.join(ROOT, "Hadamard256", "ClassicalGS")
cgs = {int(f[1:-5]) for f in os.listdir(cdir)} if os.path.isdir(cdir) else set()
fin = open(os.path.join(ROOT, "Hadamard256Infl", "Final.lean")).read()
infl = {int(x) for x in re.search(r"def inflOrders : List ℕ := \[([^\]]*)\]", fin).group(1).split(",")}
def lean_list(path, name):
    txt = open(os.path.join(ROOT, path)).read()
    return {int(x) for x in re.search(rf"def {name} : List ℕ := \[([^\]]*)\]", txt).group(1).split(",")}


l4 = lean_list("L4/All.lean", "l4Orders") | lean_list("L4/AllDense.lean", "denseOrders")
l5 = lean_list("Miyamoto/Instances.lean", "l5Orders")
l6 = lean_list("CW/All.lean", "l6Orders")
dense2 = lean_list("Hadamard256/Dense.lean", "denseOrders2")
rem = {}
for r in idx:
    n = int(r["order"])
    if n in gs or n in pal or n in cgs or n in infl or n in l4 or n in l5 or n in l6 or n in dense2:
        continue
    key = ("classical existence (not discharged in Lean)" if r["classification"] == "classical existence"
           else f"round {r['round']}: {r['construction']}")
    rem.setdefault(key, []).append(n)
tot = sum(map(len, rem.values()))
json.dump({"note": "Base orders not discharged in Lean, grouped by family (empty: Hadamard256.universal256 has no "
                   "hypothesis; all 1003 base orders are discharged by the sources counted in discharged). "
                   "Regenerate with scripts/remaining_by_family.py.",
           "discharged": {"modular_gs_words": len(gs), "paley": len(pal), "classical_gs_words": len(cgs), "inflation_L3": len(infl), "L4": len(l4), "L5_miyamoto": len(l5), "L6_cooper_wallis": len(l6), "dense_6108_9708": len(dense2)},
           "total": tot, "families": {k: sorted(v) for k, v in sorted(rem.items())}},
          open(os.path.join(ROOT, "data", "remaining_by_family.json"), "w"), indent=1)
print("remaining", tot)
for k, v in sorted(rem.items()):
    print(f"{len(v):4d}  {k}")
