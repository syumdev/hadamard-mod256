# Lean 4 proof of the universal M256 theorem

Lean `v4.37.0-rc1` + Mathlib (same pin as `../lean`).

```lean
theorem Hadamard256.universal256 : ∀ L : ℕ, 0 < L → MHExists 256 (4 * L)
```

For every `L ≥ 1` there is a ±1 integer matrix `H` of order `4L` with `H Hᵀ ≡ 4L · I (mod 256)`.
The theorem has **no hypotheses**; all 1003 finite base obligations are discharged in Lean.

**Trusted base.** `#print axioms universal256` (saved in `print_axioms_universal256.txt`) lists:
- `propext`, `Classical.choice` and `Quot.sound`;
- **755** `*._native.native_decide.ax_1_1` axioms, one per finite certificate check.

These 755 trust Lean's compiler and code generator, including the precompiled checker libraries
`GSCheck`, `L4Check` and `CWCheck`. They do not mean the kernel re-derived the checks.
`scripts/check_axioms.py` confirms that every native axiom belongs to a whitelisted certificate
declaration (none from `Negative*.lean`), that there is no `sorryAx` and no custom axiom, and that
the statement is exact.

| Source | Native axioms |
|---|---:|
| Couplings | 1 |
| Modular GS words | 97 |
| Classical GS words | 212 |
| L3 inflation | 201 |
| L4 | 22 |
| L5 Miyamoto | 21 |
| L6 Cooper–Wallis | 199 |
| Dense 6108 / 9708 | 2 |

Paley I/II (466 orders) and all general lemmas use the standard axioms only.

**What this is not:**
- It is not a kernel-only (`decide`) proof.
- It says nothing about exact Hadamard matrices, or about any modulus other than 256 and its
  divisors.
- It has not been peer reviewed.

The conditional theorems below are kept as intermediate milestones:

```lean
theorem Hadamard256.universal256_of
    (hBase : ∀ n ∈ baseOrders256, MHExists 256 n) : ∀ L, 0 < L → MHExists 256 (4 * L)
theorem Hadamard256.universal256_of_remaining  (h : ∀ n ∈ remainingOrders256, …) : …
theorem Hadamard256.universal256_of_remaining2 (h : ∀ n ∈ remainingOrders2, …) : …
theorem Hadamard256.universal256_of_remaining3 (h : ∀ n ∈ remainingOrders3, …) : …
theorem Hadamard256.universal256_of_remaining4 (h : ∀ n ∈ remainingOrders4, …) : …
theorem Hadamard256.universal256_of_remaining5 (h : ∀ n ∈ remainingOrders5, …) : …
```

- `MHExists 256 n`: there is a ±1 integer matrix `H : Matrix (Fin n) (Fin n) ℤ` with
  `H Hᵀ ≡ n I (mod 256)` (row Gram, entrywise; `isMH_iff_congr`).
- `baseOrders256`: the 1003 base orders `a + 256 j` (`j < h_a`) of the 32-row ledger.
- `remainingOrders256`: the 906 base orders not discharged by the modular GS-word certificates.
- `remainingOrders2`: those minus the 466 Paley I/II orders and the classical orders with GS-word
  certificates (currently 212), giving 228.
- `remainingOrders3`: those minus Track L3's 54 inflation, bordered and realification witnesses.
  Currently 174, all of them classical (`remainingOrders3_classical`, kernel `decide`).
- `remainingOrders4`: those minus Track L4 (`L4.l4AllOrders`, 22) and Track L5 (`Miyamoto.l5Orders`,
  45), leaving 107, all classical.
- `remainingOrders5`: those minus Track L6 (Cooper–Wallis, 105). `#eval` gives `[6108, 9708]`, and
  `remainingOrders5_eq` proves it by kernel `decide`. These two orders are discharged by explicit
  dense matrices (`Hadamard256.Dense`), which gives `universal256`. `data/remaining_by_family.json`
  is now empty and records what discharged each base order.

## What is proved where

| Item | Lean | Checked by |
|---|---|---|
| Lemmas A–D (GS array, multigroup GS, core composition + normalization, tensor, residue induction) | `Hadamard128/*.lean` | Verbatim copies of `../lean/Hadamard128/{Basic,CompositionCore,Composition,Normalize,Tensor,Induction,GS,Multigroup,MultigroupGS}.lean`, all proved for an arbitrary modulus `M`. `cmp` against `../lean` to confirm. |
| Generic M256 assembly (`2^s · odd` reduction) | `Hadamard256/Ledger.lean` `universal_of_rules256` | Standard axioms |
| Ledger: 32 rows, `d ∈ {1,2}`, `b(a−d) = a + 256h`, `1 ≤ h ≤ b`, residues = `{4,12,…,252}` | `ledger_arith`, `table_residues`, `table_rows` | Kernel `decide` |
| Base set: membership characterization, 1003 orders, no duplicates, max 45804 | `mem_base_iff`, `baseOrders_length`, `baseOrders_nodup`, `baseOrders_max` | Structural proofs plus kernel `decide` |
| Index classification `852 + 24 + 127` partitions the base set | `classes_length`, `classes_cover`, `classes_sub`, `classes_nodup` | Kernel `decide` on a sorted, tagged list (linear size), plus structural proofs |
| 32 couplings (`IsCoupling b d P`: skew, `PPᵀ = (b−1)I` exactly, zero diagonal blocks, signed-permutation blocks) | `Couplings.lean` `couplings_ok`, `coupling_exists` | `native_decide` on `m256/reports/couplings.json` (one axiom) |
| 97 GS-word modular witnesses | `GSCheck/Basic.lean` (checker), `Hadamard256/GSCheckSound.lean` `checkGSN_sound`, `Words/W<n>.lean` `mh<n>` | Soundness proved against Lemma A. One `native_decide` per order runs the precompiled checker. |
| Paley I/II for 466 classical orders (Track L2) | `Paley/*.lean` `Paley.paley_orders` | Standard axioms only. Copied from `../lean/Paley/{Jacobsthal,Construction,PrimePower,Instances}.lean`; only the `import Paley.Basic` line changes to `import Hadamard128.Basic`, since that file was byte-identical. Its `MHExists` is therefore literally `Hadamard128.MHExists`. |
| Classical orders with GS words (Track C) | `Hadamard256/ClassicalGS/C<n>.lean`, `ClassicalGSAll.lean` `mh_classical_gs` | Same `checkGSN` machinery: one `native_decide` per order. Currently 892, 1132 and 1244 (exact zero periodic autocorrelation, so the premises hold mod 256). |
| 54 inflation, bordered, conference and complex realification witnesses (Track L3) | `Hadamard256Infl/*.lean` `Hadamard256.infl54` | General lemmas use standard axioms only (Lemma 4 `inflate_gram`/`isMH_inflate`, corner selection, rank-2/4 steps, group-circulant patch `cpatch_step`, bordered GS, conference and complex realification, Paley kit seeds). Plus 201 `native_decide` finite checks. Merged from `../lean` (see below). |
| 22 orders by abelian-group / bordered GS certificates and dense packed matrices (Track L4) | `L4/*`, `L4Check/*` (precompiled checkers) `Hadamard256.L4.l4_all_orders` | Checker soundness (`checkAbel_sound`, `checkBord_sound`, `checkHad_sound`, `patch4_isMH`) uses standard axioms. Plus one `native_decide` check per order. Orders: 92, 116, 156, 172, 668, 716, 1676, 1772, 2092, 2292; the 4 non-cyclic orders 14812, 16308, 26604, 45036 that the cyclic checker rejects; and 8 dense ones, 1388, 1916, 2148, 2636, 3148, 3292, 3532, 8956 (about 31 MB of packed data in `L4/Dense/`; X8956 takes about 14 min). |
| 45 orders by Miyamoto I (Track L5) | `Miyamoto/*` `Miyamoto.l5_orders` | `miyamoto_hadamard`, `miyamoto_pp`, `bordered_exact`, `circ_set_commZ` and the other general lemmas use standard axioms. Plus 21 `native_decide` checks on input words. |
| 105 orders by Cooper–Wallis (Track L6) | `CW/*`, `CWCheck/*` (precompiled checkers) `Hadamard256CW.l6_mh` | `cw_hadamard`, `kron4_gram`, `gs_circ_gram`, `Cm_gram`, `turyn_W`, `cw_turyn`, `cw_explicit` and the checker soundness lemmas use standard axioms. Plus 199 `native_decide` checks. |
| 6108 and 9708 by explicit dense matrices | `Hadamard256/Dense/X6108.lean`, `X9708.lean`, `Hadamard256/Dense.lean` `dense_orders2` | Track L4's `L4Check.checkHad` (soundness `L4.checkHad_sound`, standard axioms), one `native_decide` each. The data are the math74 matrices, re-checked exact (gcd 0 on rows and columns) by `verifier/build/mhcheck -m 0` (C++) and the numpy engine on exactly the embedded bits. The sha256 values are in `data/dense/manifest.json`. Negative control: `Hadamard256/NegativeDense256.lean` flips only entry (0,0) and is rejected. |
| Negative controls | `NegativeTests.lean` | Rejects a flipped word sign (2396, 45548), a wrong order, mod 512 for 2396, a corrupted coupling (d = 1 and d = 2) and a wrong block size. Mod 512 is accepted for 3788, whose gcd is 512. |

### GS-word certificates

`GSCheck.checkGSN M n W` is a plain `Bool` function: premises 1–3 of Lemma A mod `M` for the cyclic
groups `ℤ/m_a`, the ±1 alphabet, and `4 Σ m_a = n`. `checkGSN_sound` proves
`checkGSN M n W = true → MHExists M n` by reducing it to `Hadamard128.multigroup_exists`. The checker
module imports only Lean core and is built with `precompileModules = true`, so `native_decide` runs it
natively. The largest certificate (45548, one group of length 11387, about 5·10⁸ products) builds in
about 30 s.

**Families:** round 0 (24 initial: quadratic-character and product-character quadruples), round 1
(54 multigroup GS), round 3 (2 quaternion product + GS), rounds 4–5 (14 character GS), and round 7
direct (3: 3820, 10444, 12692).

**Words:** exported by `scripts/export_words.py`, which runs in a copy of `m256/work` and captures
exactly the arrays that `build_witness.py` passes to `gs_stream`. The round-7 direct words live on
`ℤ_a × ℤ_b` with `gcd(a, b) = 1`. They are re-indexed to `ℤ_{ab}` by the CRT map
`t ↦ (t mod a, t mod b)`. This is a group isomorphism, so the premises are unchanged, but the
Lean-certified matrix is the cyclic-index GS array, not the kit's product-index layout.

## Trusted base

- **Standard axioms only:** general lemmas, ledger facts and `checkGSN_sound` use only `propext`,
  `Classical.choice` and `Quot.sound`.
- **`native_decide`:** `universal256_of` adds the `couplings_ok` axiom. `universal256_of_remaining`
  adds that and one `Words.check<n>` axiom per GS certificate (97). `universal256_of_remaining2`
  additionally adds one `ClassicalGS.check<n>` axiom per classical GS certificate (currently 3).
  `Paley.paley_orders` adds no native axioms. `infl54` adds 201 L3 `native_decide` axioms
  (`check_axioms.py` whitelists exactly the L3 declarations whose proofs call `native_decide`);
  `universal256_of_remaining3` therefore has 1 + 97 + 212 + 201 = 511 native axioms;
  `universal256_of_remaining4` adds the L4 and L5 axioms. `universal256` has 755 in all (table
  above). `check_axioms.py` whitelists, by
  full name, exactly the declarations in `Hadamard256Infl/`, `L4/` and `Miyamoto/` whose proofs call
  `native_decide` (negative-control files `Negative*.lean` excluded, so no main theorem may use
  them), and prints the L4 and L5 lists. These trust the Lean compiler
  and, for the checker, the native code compiled from `GSCheck/Basic.lean`.
- **Enforcement:** `scripts/check_axioms.py` checks this footprint, the absence of `sorryAx`, and
  the exact statements.
- **Data transport only:** `scripts/gen_data256.py` writes `Hadamard256/Data.lean` and
  `Hadamard256/Words/*.lean`. Every property is re-checked in Lean.

## Not proved here

Nothing among the finite obligations: `data/remaining_by_family.json` has `total: 0`. The
discharged counts are 97 modular GS, 466 Paley, 212 classical GS, 54 L3, 22 L4, 45 L5, 105 L6 and
2 dense, which sum to 1003. The trusted-base caveats above still apply.

### Superseded table (hypothesis of `universal256_of_remaining`, before Paley / classical GS / L3)

| Family | Count | Orders |
|---|---:|---|
| Classical existence | 852 | |
| R6 rank-2/4 inflation | 32 | 2876, 7916, 8380, … (see JSON) |
| R6 iterated inflation | 3 | 6332, 12476, 21436 |
| R6 dyadic rank-8 inflation | 2 | 3004, 5308 |
| R7 octonion inflation | 4 | 10236, 10748, 11516, 14316 |
| R9 conference inflation | 4 | 6652, 8156, 12532, 13556 |
| R10 conference / weighted arbitrary-corner inflation | 2 | 4348, 20428 |
| R11 complex inflation | 2 | 4076, 7148 |
| R12 lexicographic / amicable inflation | 3 | 5884, 7388, 7628 |
| R2 bordered GS | 2 | 8396, 19148 |

## Adding classical GS-word certificates (re-run when Track C writes more files)

```sh
python3 scripts/gen_classical_gs.py      # reads ../m256/classical/gs_words/*.json, pre-checks, emits Lean
python3 scripts/remaining_by_family.py   # refreshes data/remaining_by_family.json
lake build && python3 scripts/check_axioms.py
```

`gen_classical_gs.py` accepts `"words"` (4 words, one cyclic group), `"groups"`, or `"words"` with
`"group": [t, s]` (index `j1*s + j2` on `Z_t × Z_s`). In the last case it accepts only
`gcd(t, s) = 1` and re-indexes to `Z_ts` by the CRT isomorphism `x ↦ (x mod t, x mod s)`, which
preserves the premises. Words may be
`+`/`-` strings or ±1 lists. Each file is checked for the alphabet, lengths, `4 Σ m = n` and Lemma A
premises mod 256 before it is emitted, and rejected files are reported. Only orders that the index
classifies as classical are accepted.

## Merge of Track L3 (`../lean`)

- **Source:** `Hadamard256Infl/*` copied, except `Hadamard256Infl/Paley/*` (identical to L2 apart from
  import lines) and the scratch file `Test.lean`.
- **Imports:** `import Hadamard256Infl.Paley.X` becomes `import Paley.X`. `import Hadamard128.Main`
  becomes `import Hadamard128.Exact`, which holds verbatim copies of `HadamardExists` and
  `HadamardExists.mh`, so the M128 certificate modules and axioms are not imported.
- **Renamed clashing names**, at word boundaries in L3's files only: `A4` → `cornerA4` (the 4×4
  corner matrix; ours is coupling data), `parseSign` → `inflParseSign`, `toArr` → `inflToArr`.
- **Checked, no clash:** `rep`, `rev`, `A2` (vs `Paley.A2`, a different namespace that already
  coexisted in L3), the `G_*` / `G2_*` abbrevs, the `fact*` instances, and `pm_neg` (vs
  `Hadamard128.pm_neg`, which already coexisted in L3).

### The "Stack overflow detected" on plain `lake build`

- **Cause:** Lake 4.37 warns for every import of a Mathlib module ("designed for use with the module
  system; consider adding `module`") and replays the logged warnings of all transitively built jobs
  in each later job's output. For the root targets, the replayed log reached millions of lines
  (about 16M lines and 3.2 GB here), and Lake aborted with `Stack overflow detected` (exit 134)
  after the last module had compiled. All the Lean modules themselves had compiled successfully.
- **Fix:** `allowNonModules = true` in `lakefile.toml`, Lake's documented opt-out for packages whose
  files are not module-system files. Ours are not. This applies to `../lean` as well.

## Merges of Track L4 (`../lean`) and Track L5 (`../lean`)

- **Copies:** both projects' copies of lean files (`GSCheck`, `Hadamard128/*`, `GSCheckSound`, the
  L3 files they use, `Paley/*`) were confirmed byte-identical with `cmp` and dropped in favour of
  ours.
- **Merged:** L4's final state (`L4.lean`, `L4Check/*`, `L4/*` including `Dense*`, `AllDense` and
  `NegativeDense`) and L5's `Miyamoto/*` and `Miyamoto.lean`, all byte-identical to the sources. No
  source edits were needed: there are no name clashes with lean or between the two tracks.

## Merge of Track L6 (`../lean`)

- **Copies:** its `Hadamard128/` (10 files plus the root) was confirmed byte-identical to ours with
  `cmp` and dropped in favour of ours.
- **Merged:** `CW/` and `CWCheck/` (`precompileModules = true`) and the roots `CW.lean` and
  `CWCheck.lean`, all byte-identical to the source. There are no name clashes.
- **`CW/Circ.lean`:** our `Hadamard256Infl/Circ.lean` with the namespace renamed to
  `Hadamard256CW`. Kept as is.

## Dense certificates for 6108 and 9708

- **Generator:** `scripts/gen_dense256.py` decodes the math74 PNGs with Track C's decoder, packs
  them in L4's hex format, decodes that hex back, and writes the packed rows to `data/dense/X<n>.packed`.
- **Independent check:** `../verifier/build/mhcheck --packed n -m 0 -m 256` and the numpy engine
  confirm the embedded data are exact Hadamard (gcd 0). Their JSON reports are next to the packed
  files.

| Order | sha256 of embedded hex data | Packed-rows sha256 (= Track C's) | Lean build |
|---|---|---|---:|
| 6108 | `f23bfa218054aee290531fe396668df4f7f856e894182d4a9a44340b8234fdeb` | `63a9f1fd2b9339d859bb3cf78c86335b483bc2b6061099fb5e74ee93a74410ed` | 228 s |
| 9708 | `429102b0c70f97aa0c798addeab3372ba157aecc96b3f0ae54c7b27179d0785f` | `42a345f90446c08ab98f4174e051f908cb6a12d4cb81e77f3d858fa3c1022eb8` | 879 s |

`logs/` keeps the axiom-audit logs and the fresh-clone verification record (`logs/FRESH_CLONE_VERIFICATION.md`). The full build logs are in the campaign archive (`../ARCHIVE.md`).

## Build

```sh
cp -c -R ../lean/.lake/packages .lake/packages   # reuse the Mathlib build
lake build
python3 scripts/check_axioms.py
```
