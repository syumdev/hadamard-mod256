"""Two-sided audit (objective B).  Runs AuditTwo.lean and fails unless:
* every two-sided general lemma uses only propext / Classical.choice / Quot.sound;
* universal256_two_of uses additionally only the couplings certificate;
* universal256_two uses the standard axioms plus native_decide certificate axioms, each of which
  belongs to a whitelisted declaration: the row-only whitelists of check_axioms.py (couplings,
  GS words, L3/L4/L5/L6/D tracks) or a declaration under Two/ whose proof calls native_decide
  (Negative*.lean excluded); no sorryAx, nothing from a negative control;
* the statements of universal256_two / universal256_two_of are exactly as documented;
* writes print_axioms_universal256_two.txt."""
import re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
STD = {"propext", "Classical.choice", "Quot.sound"}
COUP = re.compile(r"^Hadamard256\.couplings_ok\._native\.native_decide\.ax_\d+_\d+$")
WORD = re.compile(r"^Hadamard256\.Words\.check\d+\._native\.native_decide\.ax_\d+_\d+$")
CWORD = re.compile(r"^Hadamard256\.ClassicalGS\.check\d+\._native\.native_decide\.ax_\d+_\d+$")
NATIVE = re.compile(r"^([\w.']+)\._native\.native_decide\.ax_\d+_\d+$")


def native_decls(sub):
    out = set()
    for f in sorted((ROOT / sub).rglob("*.lean")):
        if f.name.startswith("Negative"):
            continue
        ns, decl = [], None
        for line in f.read_text().splitlines():
            m = re.match(r"\s*namespace\s+(\S+)", line)
            if m:
                ns.append(m.group(1)); continue
            m = re.match(r"\s*end\s+(\S+)\s*$", line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop(); continue
            m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                         r"(?:theorem|lemma|def|instance)\s+(\S+)", line)
            if m:
                decl = ".".join(ns + [m.group(1)])
            elif re.match(r"\s*example\b", line):
                decl = None
            if "native_decide" in line and decl:
                out.add(decl)
    return out


WL = {"L3": native_decls("Hadamard256Infl"), "L4": native_decls("L4"), "L5": native_decls("Miyamoto"),
      "L6": native_decls("CW"), "D": native_decls("Hadamard256/Dense"), "TWO": native_decls("Two")}


def in_wl(a, t):
    m = NATIVE.match(a)
    return bool(m) and m.group(1) in WL[t]


def cert_src(a):
    if COUP.match(a): return "couplings"
    if WORD.match(a): return "modular GS words"
    if CWORD.match(a): return "classical GS words"
    for t in ("L3", "L4", "L5", "L6", "D", "TWO"):
        if in_wl(a, t): return t
    return None


GENERAL = ["Hadamard128." + x for x in [
    "isMH2_of_exact", "gram_comm_of_exact", "rowOnly_not_col", "not_mh_imp_mh2", "Qof_smul", "Qof_mul_U",
    "Qof_isCoupling", "composed_transpose", "composed_isMH2", "coreData2_of_MH2", "compose_from_inputs2",
    "residue_induction2", "mh2Exists_pow_two_mul", "gsArray_transpose", "gs_gram_col", "gs_gram_gen_col",
    "multigroup_exists2"]] + ["Hadamard256." + x for x in [
    "checkGSN_sound2", "universal_of_rules256_two", "patch4_transpose", "patch4_isMH2", "bordered_isMH2",
    "L4.checkAbel_sound2", "L4.checkBord_sound2", "L4.checkHad0_sound2", "inflate_transpose", "isMH2_inflate",
    "corner_select_gen2", "exact_corner4_2", "exact_corner2_2", "kitI_isMH2", "kitII_isMH2", "rank4_isMH2",
    "rank4_of_hadamard2", "rank2_step2", "cpatch_isMH2", "cpatch_step2", "conf_mhExists2",
    "complex_inflate2", "remainingOrders5_eq"]] + ["Paley.paley2_orders"]

out = subprocess.run(["lake", "env", "lean", "AuditTwo.lean"], cwd=ROOT, capture_output=True, text=True)
text = out.stdout + out.stderr
if out.returncode != 0:
    print(text); sys.exit(1)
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
    print(("OK  " if good else "BAD ") + f"{name}: std={sorted((ax or set()) & STD)} native={len(extra)}")


for name in GENERAL:
    ax = found.get(name)
    report(name, ax is not None and ax <= STD, ax)
ax = found.get("Hadamard256.universal256_two_of")
report("Hadamard256.universal256_two_of", ax is not None and all(a in STD or COUP.match(a) for a in ax), ax)
for name in ["Hadamard256.Words.mh2_gs", "Hadamard256.ClassicalGS.mh2_classical_gs", "Miyamoto.l5_orders2",
             "Hadamard256CW.l6_mh2", "Hadamard256.L4.l4_all_orders2", "Hadamard256.Dense.dense2_orders2",
             "Hadamard256.infl54_2", "Hadamard256.base_two", "Hadamard256.universal256_two"]:
    ax = found.get(name)
    good = ax is not None and "sorryAx" not in ax and all(a in STD or cert_src(a) for a in ax)
    report(name, good, ax)
    if ax:
        by = {}
        for a in ax:
            if a not in STD:
                by[cert_src(a)] = by.get(cert_src(a), 0) + 1
        print("      by source:", dict(sorted(by.items(), key=lambda kv: str(kv[0]))))
ax = found.get("Hadamard256.universal256_two") or set()
ok &= STD <= ax
neg = [a for a in ax if "neg" in a.lower()]
if neg:
    ok = False; print("BAD depends on negative controls:", neg)
two = sorted(NATIVE.match(a).group(1) for a in ax if in_wl(a, "TWO"))
print(f"new (Two/) certificate declarations used by universal256_two: {len(two)} of {len(WL['TWO'])} whitelisted")
for d in two:
    print("   ", d)
for stmt in ["Hadamard256.universal256_two : ∀ (L : ℕ), 0 < L → Hadamard128.MH2Exists 256 (4 * L)",
             "Hadamard256.universal256_two_of :\n  (∀ n ∈ Hadamard256.baseOrders256, Hadamard128.MH2Exists 256 n) → ∀ (L : ℕ), 0 < L → Hadamard128.MH2Exists 256 (4 * L)",
             "def Hadamard128.MH2Exists : ℕ → ℕ → Prop :=\nfun M n => ∃ H, Hadamard128.IsMH2 M H",
             "def Hadamard128.IsMH2.{u_1} : {ι : Type u_1} → ℕ → [Fintype ι] → [DecidableEq ι] → Matrix ι ι ℤ → Prop :=\nfun {ι} M [Fintype ι] [DecidableEq ι] H => Hadamard128.IsMH M H ∧ Hadamard128.IsMH M H.transpose"]:
    if " ".join(stmt.split()) not in " ".join(text.split()):
        ok = False; print("BAD statement changed or missing:", stmt.split(" :")[0])
m = re.search(r"'Hadamard256\.universal256_two' depends on axioms: \[[^\]]*\]", text, re.S)
(ROOT / "print_axioms_universal256_two.txt").write_text((m.group(0) if m else "MISSING") + "\n")
print("TWO-SIDED AXIOM AUDIT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
