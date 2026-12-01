"""Run Audit.lean and fail unless the axiom footprint is exactly as documented:
* general lemmas and ledger facts: only propext / Classical.choice / Quot.sound;
* universal256_of: additionally only the couplings_ok native_decide axiom;
* universal256_of_remaining and Words.mh_gs: additionally only the Words.check<n> native_decide
  axioms (one per GS-word certificate);
* nothing uses sorryAx; the two main statements are unchanged."""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STD = {"propext", "Classical.choice", "Quot.sound"}
GENERAL = ["Hadamard128.multigroup_exists", "Hadamard128.gs_gram", "Hadamard128.compose_from_inputs",
           "Hadamard128.coreData_of_MH", "Hadamard128.mhExists_pow_two_mul", "Hadamard128.residue_induction",
           "Hadamard256.checkGSN_sound", "Hadamard256.universal_of_rules256", "Hadamard256.ledger_arith",
           "Hadamard256.baseOrders_mem", "Hadamard256.baseOrders_length", "Hadamard256.baseOrders_nodup",
           "Hadamard256.baseOrders_max", "Hadamard256.classes_length", "Hadamard256.classes_cover",
           "Hadamard256.classes_sub", "Hadamard256.classes_nodup", "Hadamard256.remainingOrders_length",
           "Paley.paley_orders"]
COUP = re.compile(r"^Hadamard256\.couplings_ok\._native\.native_decide\.ax_\d+_\d+$")
WORD = re.compile(r"^Hadamard256\.Words\.check\d+\._native\.native_decide\.ax_\d+_\d+$")
CWORD = re.compile(r"^Hadamard256\.ClassicalGS\.check\d+\._native\.native_decide\.ax_\d+_\d+$")

def native_decls(sub):
    """Full names of the declarations under ROOT/sub whose proofs call native_decide.  Negative
    controls (files named Negative*.lean) are excluded: no main theorem may depend on them."""
    out = set()
    for f in sorted((ROOT / sub).rglob("*.lean")):
        if f.name.startswith("Negative"):
            continue
        ns, decl = [], None
        for line in f.read_text().splitlines():
            m = re.match(r"\s*namespace\s+(\S+)", line)
            if m:
                ns.append(m.group(1))
                continue
            m = re.match(r"\s*end\s+(\S+)\s*$", line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop()
                continue
            m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                         r"(?:theorem|lemma|def|instance)\s+(\S+)", line)
            if m:
                decl = ".".join(ns + [m.group(1)])
            elif re.match(r"\s*example\b", line):
                decl = None  # examples (negative controls) produce no named axiom used elsewhere
            if "native_decide" in line and decl:
                out.add(decl)
    return out


NATIVE = re.compile(r"^([\w.']+)\._native\.native_decide\.ax_\d+_\d+$")
WL = {"L3": native_decls("Hadamard256Infl"), "L4": native_decls("L4"), "L5": native_decls("Miyamoto"),
      "L6": native_decls("CW"), "D": native_decls("Hadamard256/Dense")}
L3NAMES = WL["L3"]


def in_wl(a, track):
    m = NATIVE.match(a)
    return bool(m) and m.group(1) in WL[track]


def infl_ok(a):
    return in_wl(a, "L3")


L3GENERAL = ["inflate_gram", "isMH_inflate", "exact_corner4", "exact_corner2", "rank4_step", "rank2_step",
             "cpatch_step", "cpatch_isMH", "hloc_of_check", "bordered_isMH", "conference_realify",
             "complex_realify", "conf_inflate", "conf_corner_select", "complex_inflate", "kitI_isMH",
             "kitII_isMH", "kitConf_isConf", "gs4_isMH"]

out = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT, capture_output=True, text=True)
text = out.stdout + out.stderr
if out.returncode != 0:
    print(text)
    sys.exit(1)
found = {}
for m in re.finditer(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    found[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
for m in re.finditer(r"'([\w.]+)' does not depend on any axioms", text):
    found[m.group(1)] = set()
ok = True


def report(name, good, ax):
    global ok
    ok &= good
    extra = sorted(a for a in (ax or set()) if a not in STD)
    print(("OK  " if good else "BAD ") + f"{name}: std={sorted((ax or set()) & STD)} "
          f"native={len(extra)}{' ' + str(extra[:3]) if extra and len(extra) <= 3 else ''}")


for name in GENERAL:
    ax = found.get(name)
    report(name, ax is not None and ax <= STD, ax)
ax = found.get("Hadamard256.coupling_exists")
report("Hadamard256.coupling_exists", ax is not None and all(a in STD or COUP.match(a) for a in ax), ax)
ax = found.get("Hadamard256.universal256_of")
report("Hadamard256.universal256_of", ax is not None and all(a in STD or COUP.match(a) for a in ax), ax)
for name in ("Hadamard256.Words.mh_gs", "Hadamard256.universal256_of_remaining"):
    ax = found.get(name)
    good = ax is not None and all(a in STD or COUP.match(a) or WORD.match(a) for a in ax) and "sorryAx" not in ax
    report(name, good, ax)
ax = found.get("Hadamard256.ClassicalGS.mh_classical_gs")
report("Hadamard256.ClassicalGS.mh_classical_gs", ax is not None and all(a in STD or CWORD.match(a) for a in ax), ax)
ax = found.get("Hadamard256.universal256_of_remaining2")
report("Hadamard256.universal256_of_remaining2", ax is not None and "sorryAx" not in ax and
       all(a in STD or COUP.match(a) or WORD.match(a) or CWORD.match(a) for a in ax), ax)
nc = len([a for a in (ax or set()) if CWORD.match(a)])
print(f"classical GS-word native_decide axioms in universal256_of_remaining2: {nc}")
m = re.search(r"^(\d+)\s*$", text, re.M)
print(f"#eval remainingOrders2.length = {m.group(1) if m else '?'}")
for name in ["Hadamard256." + x for x in L3GENERAL] + ["Hadamard256.remainingOrders3_classical"]:
    ax = found.get(name)
    report(name, ax is not None and ax <= STD, ax)
ax = found.get("Hadamard256.infl54")
report("Hadamard256.infl54", ax is not None and all(a in STD or infl_ok(a) for a in ax), ax)
ni = len([a for a in (ax or set()) if infl_ok(a)])
print(f"L3 native_decide axioms in infl54: {ni} (whitelist {len(L3NAMES)} declarations)")
ok &= ni == 201
ax = found.get("Hadamard256.universal256_of_remaining3")
report("Hadamard256.universal256_of_remaining3", ax is not None and "sorryAx" not in ax and
       all(a in STD or COUP.match(a) or WORD.match(a) or CWORD.match(a) or infl_ok(a) for a in ax), ax)
for name in ["Hadamard256.L4.patch4_isMH", "Hadamard256.L4.checkAbel_sound", "Hadamard256.L4.checkBord_sound",
             "Hadamard256.L4.checkHad_sound",
             "Miyamoto.miy_gram", "Miyamoto.miy_pm", "Miyamoto.miyamoto_hadamard", "Miyamoto.miyamoto_pp",
             "Hadamard256.bordered_exact", "Hadamard256.circ_set_commZ", "Miyamoto.exact_of_gs",
             "Miyamoto.exact_of_bordered"]:
    ax = found.get(name)
    report(name, ax is not None and ax <= STD, ax)
for name, track, want in [("Hadamard256.L4.l4_all_orders", "L4", len(WL["L4"])),
                          ("Miyamoto.l5_orders", "L5", len(WL["L5"]))]:
    ax = found.get(name)
    report(name, ax is not None and all(a in STD or in_wl(a, track) for a in ax), ax)
    n = len([a for a in (ax or set()) if in_wl(a, track)])
    print(f"{track} native_decide axioms in {name}: {n} (whitelist {want} declarations: "
          f"{', '.join(sorted(WL[track]))})")
    ok &= n == want
ax = found.get("Hadamard256.universal256_of_remaining4")
report("Hadamard256.universal256_of_remaining4", ax is not None and "sorryAx" not in ax and
       all(a in STD or COUP.match(a) or WORD.match(a) or CWORD.match(a) or infl_ok(a) or in_wl(a, "L4")
           or in_wl(a, "L5") for a in ax), ax)
for name in ["Hadamard256CW." + x for x in ["cw_hadamard", "kron4_gram", "gs_circ_gram", "Cm_gram", "turyn_W",
             "cw_turyn", "cw_explicit", "amic_of_check", "sum_of_check", "pm_of_check", "T_of_corr"]] + \
            ["Hadamard256.remainingOrders5_eq"]:
    ax = found.get(name)
    report(name, ax is not None and ax <= STD, ax)
for name, track in [("Hadamard256CW.l6_mh", "L6"), ("Hadamard256.Dense.dense_orders2", "D")]:
    ax = found.get(name)
    report(name, ax is not None and all(a in STD or in_wl(a, track) for a in ax), ax)
    n = len([a for a in (ax or set()) if in_wl(a, track)])
    print(f"{track} native_decide axioms in {name}: {n} (whitelist {len(WL[track])}"
          + (f": {', '.join(sorted(WL[track]))})" if track == "D" else ")"))
    ok &= n == len(WL[track])


def cert_ok(a):
    return (COUP.match(a) or WORD.match(a) or CWORD.match(a) or
            any(in_wl(a, t) for t in ("L3", "L4", "L5", "L6", "D")))


ax = found.get("Hadamard256.universal256_of_remaining5")
report("Hadamard256.universal256_of_remaining5", ax is not None and all(a in STD or cert_ok(a) for a in ax), ax)
# The unconditional theorem: exactly the three standard axioms plus whitelisted certificate
# axioms; nothing from a Negative* file (those are not in any whitelist), no sorryAx.
ax = found.get("Hadamard256.universal256")
good = ax is not None and STD <= ax and all(a in STD or cert_ok(a) for a in ax) and "sorryAx" not in ax
report("Hadamard256.universal256", good, ax)
neg = [a for a in (ax or set()) if "neg" in a.lower()]
if neg:
    ok = False
    print("BAD universal256 depends on negative-control declarations:", neg)
nat = sorted(a for a in (ax or set()) if a not in STD)
by = {t: len([a for a in nat if in_wl(a, t)]) for t in ("L3", "L4", "L5", "L6", "D")}
by["couplings"] = len([a for a in nat if COUP.match(a)])
by["modular GS words"] = len([a for a in nat if WORD.match(a)])
by["classical GS words"] = len([a for a in nat if CWORD.match(a)])
print(f"universal256: {len(nat)} native_decide certificate axioms by source {by}; standard: {sorted((ax or set()) & STD)}")
ok &= sum(by.values()) == len(nat)
m3 = re.findall(r"^(\d+)\s*$", text, re.M)
print(f"#eval remainingOrders2/3/4.length = {m3}")
nw = len([a for a in found.get("Hadamard256.universal256_of_remaining", set()) if WORD.match(a)])
print(f"GS-word native_decide axioms in universal256_of_remaining: {nw}")
ok &= nw == 97
for stmt in ["Hadamard256.universal256_of : (∀ n ∈ Hadamard256.baseOrders256, Hadamard128.MHExists 256 n) → ∀ (L : ℕ), 0 < L → Hadamard128.MHExists 256 (4 * L)",
             "Hadamard256.universal256_of_remaining :\n  (∀ n ∈ Hadamard256.remainingOrders256, Hadamard128.MHExists 256 n) → ∀ (L : ℕ), 0 < L → Hadamard128.MHExists 256 (4 * L)",
             "Hadamard256.universal256_of_remaining2 : (∀ n ∈ Hadamard256.remainingOrders2, Hadamard128.MHExists 256 n) → ∀ (L : ℕ), 0 < L → Hadamard128.MHExists 256 (4 * L)",
             "Hadamard256.universal256_of_remaining3 : (∀ n ∈ Hadamard256.remainingOrders3, Hadamard128.MHExists 256 n) → ∀ (L : ℕ), 0 < L → Hadamard128.MHExists 256 (4 * L)",
             "Hadamard256.universal256_of_remaining4 : (∀ n ∈ Hadamard256.remainingOrders4, Hadamard128.MHExists 256 n) → ∀ (L : ℕ), 0 < L → Hadamard128.MHExists 256 (4 * L)",
             "Hadamard256.universal256_of_remaining5 : (∀ n ∈ Hadamard256.remainingOrders5, Hadamard128.MHExists 256 n) → ∀ (L : ℕ), 0 < L → Hadamard128.MHExists 256 (4 * L)",
             "Hadamard256.universal256 : ∀ (L : ℕ), 0 < L → Hadamard128.MHExists 256 (4 * L)"]:
    if " ".join(stmt.split()) not in " ".join(text.split()):
        ok = False
        print("BAD statement changed or missing:", stmt.split(" :")[0])
if "[6108, 9708]" not in text:
    ok = False
    print("BAD #eval remainingOrders5 is not [6108, 9708]")
else:
    print("#eval remainingOrders5 = [6108, 9708]")

# ---------------------------------------------------------------------------------------------
# lean: universal256_ind(_of) must not depend on any native_decide certificate of the
# excluded (2026-announced) orders.  Forbidden = every native_decide declaration in the instance
# files of the excluded orders; allowed = the old whitelists plus Ind.check<n>.
import ast
IND_MAIN = (ROOT / "Ind" / "Main.lean").read_text()
EXCL = ast.literal_eval(re.search(r"def exclOrders : List ℕ := (\[[^\]]*\])", IND_MAIN).group(1))
MISSING = ast.literal_eval(re.search(r"def missingOrders : List ℕ := (\[[^\]]*\])", IND_MAIN).group(1))

def native_decls_files(files):
    out = set()
    for f in files:
        ns, decl = [], None
        for line in f.read_text().splitlines():
            m = re.match(r"\s*namespace\s+(\S+)", line)
            if m: ns.append(m.group(1)); continue
            m = re.match(r"\s*end\s+(\S+)\s*$", line)
            if m and ns and ns[-1] == m.group(1): ns.pop(); continue
            m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|instance)\s+(\S+)", line)
            if m: decl = ".".join(ns + [m.group(1)])
            if "native_decide" in line and decl: out.add(decl)
    return out

excl_files = []
for n in EXCL:
    for pat in [f"L4/Inst/O{n}.lean", f"L4/Dense/X{n}.lean", f"Hadamard256/ClassicalGS/C{n}.lean",
                f"Hadamard256/Dense/X{n}.lean", f"CW/O{n}.lean", f"CW/O/O{n}.lean", f"CW/Inst/O{n}.lean", f"Miyamoto/O{n}.lean"]:
        if (ROOT / pat).exists(): excl_files.append(ROOT / pat)
FORBID = native_decls_files(excl_files)
# Miyamoto input words of excluded orders (e.g. bpm716/bsum716/bcorr716, used by mh5732 via inp716)
for f in [ROOT / "Miyamoto" / "InputWords.lean", ROOT / "Miyamoto" / "Inputs.lean"]:
    for d in native_decls_files([f]):
        if any(re.search(r"\D%d$" % n, d) for n in EXCL): FORBID.add(d)
# Stricter: any native_decide declaration outside Ind/ whose name ends in an excluded order
# (non-digit before it), or that lives in a per-order namespace O<n>, is forbidden too.
_all = [f for f in ROOT.rglob("*.lean") if ".lake" not in f.parts and "Ind" not in f.relative_to(ROOT).parts[:1]]
for d in native_decls_files(_all):
    if any(re.search(r"\D%d$" % n, d) or re.search(r"(^|\.)O%d\." % n, d) for n in EXCL): FORBID.add(d)
IND_WL = native_decls("Ind") | native_decls("Prov")  # Prov/: verbatim copy of ../lean/Prov (whitelisted there as WL["P"])
print(f"Ind audit: excluded orders {EXCL}; forbidden native decls ({len(FORBID)}): {sorted(FORBID)}")
oi = subprocess.run(["lake", "env", "lean", "AuditInd.lean"], cwd=ROOT, capture_output=True, text=True)
ti = oi.stdout + oi.stderr
fi = {m.group(1): {a.strip() for a in m.group(2).split(",") if a.strip()}
      for m in re.finditer(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", ti, re.S)}
target = "Hadamard256.Ind.universal256_ind" if not MISSING else "Hadamard256.Ind.universal256_ind_of"
axi = fi.get(target)
if oi.returncode != 0 or axi is None:
    ok = False; print("BAD AuditInd.lean failed or", target, "missing"); print(ti[-2000:])
else:
    bad = sorted(a for a in axi if (NATIVE.match(a) and NATIVE.match(a).group(1) in FORBID))
    unknown = sorted(a for a in axi if a not in STD and not COUP.match(a) and not WORD.match(a) and not CWORD.match(a)
                     and not any(in_wl(a, t) for t in WL) and not (NATIVE.match(a) and NATIVE.match(a).group(1) in IND_WL))
    nind = len([a for a in axi if NATIVE.match(a) and NATIVE.match(a).group(1) in IND_WL])
    print(f"{target}: {len(axi)} axioms, {nind} from Ind witnesses, forbidden hits {len(bad)}, unknown {len(unknown)}"
          + (f"; conditional on missingOrders = {MISSING}" if MISSING else ""))
    if "sorryAx" in axi or bad or unknown:
        ok = False; print("BAD Ind axioms:", bad, unknown)
    ctrl = found.get("Hadamard256.universal256", set())
    hits = [a for a in ctrl if NATIVE.match(a) and NATIVE.match(a).group(1) in FORBID]
    print(f"control: universal256 uses {len(hits)} of the forbidden axioms (expected > 0)")
    ok &= len(hits) > 0
print("AXIOM AUDIT (row-only and independent)", "PASS" if ok else "FAIL")
# Two-sided theorem (merged from the lean track).
if (ROOT / "AuditTwo.lean").exists():
    r = subprocess.run([sys.executable, str(ROOT / "scripts" / "check_axioms_two.py")], cwd=ROOT)
    ok = ok and r.returncode == 0
print("AXIOM AUDIT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
