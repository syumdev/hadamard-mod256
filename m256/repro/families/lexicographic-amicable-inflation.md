# Lexicographic and amicable inflation (Round 12)

## 1. Mathematical derivation

UNIVERSAL256_PROOF.md §5.5, Round 12 README. `a, b ≡ 3 (mod 4)` odd prime powers, `p = ab`, `d(x,y) = chi_a(x)` for `x ≠ 0`, `d(0,y) = chi_b(y)`. Its group-developed `D_1` is skew, zero diagonal, zero row sums, `D_1D_1^T = bI + (p-1)(I_a⊗J_b) - bJ_p`; `W = I + D_1` is binary with row/column sums 1 and Gram multiplier `b+1` on sum-zero directions when `p ≡ 1 (mod 256)`.

**lex1:** seed of order `s` with corner `A` matching the nonzero signs of a weighing matrix `Q` (`QQ^T = wI_t`); `K = Q ⊗ W + (A - Q) ⊗ J_p` is binary, acts as `A` on constants and with Gram `w(b+1)I` on the complement; if `w(b+1) ≡ s (mod 256)` Lemma 4 gives `MH_256(s + t(p-1))`. Archived: 5884 = 764 + 10·512 (`(a,b) = (19,27)`, `Q` = symmetric conference of order 10 from `F_9`, `w(b+1) = 9·28 = 252`); 7388 = 1244 + 12·512 (`(27,19)`, skew conference of order 12 from `F_11`, `11·20 = 220`).

**amicable (7628):** `s = 5580` (Paley II, q=2789), `t = 16`, `p = 129 = 3·43`. `A0A0^T = 4I`, `B0B0^T = 7I`, `A0B0^T = B0A0^T` (order 8); `M = J⊗A0 + 2I⊗B0`, `N = X⊗A0`: `MM^T = 32I`, `NN^T = 4I`, `NM^T = MN^T`; on sum-zero directions the patch is `M⊗I + N⊗D`, Gram `(32 + 43·4)I = 204 I ≡ s`; the subgroup term `128NN^T ≡ 0`. Constants act by `T = A + 128L`, `L` with even row/column sums.

## 2. Search space, constraints and algorithm

**Archived:** `solve5884.py` / `solve7388.py` (corner search `solve.corner`, `default_rng(256)`, 30000 tries) with **hard-coded seed masks** (0,152,222,1718) on `F_191` and (200,1982,360,188) on `F_311`; `solve.py` with `amicable.json` (from `amicable.py`, a DFS over weight-4 rows against `B0 = skew(8) - I`); the 1244 seed from `seedparts.py` + `filtered.cpp`, the 764 seed "recovered from Round 3's orbit-mask search" (no driver identified).

**Fresh (`lib/fam_lex.py`):**
- `discover_lex`: options `lex_options(N)`: `p ≡ 1 (mod 256)` (`p = 257, 513, ...`), `p = ab` with `a, b ≡ 3 (mod 4)` prime powers (primes or 9, 25, 27), `Q` = conference matrix of order `q+1` for `q ∈ {3,5,7,9,11,13,17,19,23}` (symmetric for `q ≡ 1`, skew-type for `q ≡ 3 mod 4`, weight `q`, Gram checked), `s = N - (q+1)(p-1)`, `q(b+1) ≡ s (mod 256)`. Seed `seed_matrix(s)`: Paley I/II, else a single-group cyclotomic GS seed **found in this run** by `fam_cyclo.discover(s)` (no saved masks). Corner: archived `solve.corner(H, Q, tries=30000)` (rng 256). `lex1_patch` checks binary/constant conditions and every local shift Gram in both orientations.
- `discover_amicable`: applicable iff `s = N - 2048 ≡ 204 (mod 256)` and Paley; `A0` recomputed by the archived `amicable.search(skew(8), 4)` (deterministic DFS), corner `solve.corner(H, sign(M), tries=10000)`; full local checks in `solve.build` at reconstruction.

## 3. Dependencies, random seeds and execution limits

corner RNG `default_rng(256)` (in archived `solve.py`). NumPy, SymPy. Reconstruction: lex1 rebuilt by `recon_later2.lex_seed` + `fam_lex.lex1_patch` and assembled densely; amicable via archived `solve.build` with `P` redirected.

Per-order wall-clock budgets of the fresh campaign (`lib/discover.py` defaults): cyclo 120 s, bordered 120 s, multigroup 1800 s (shared in-process catalog, built once per run and reused across orders), patch 300 s, cyclo_cpp 1200 s with 256 filtered.cpp trials per scheme; the later families (conference, octonion, lex, amicable, complex, weighted, quaternion) 600 s each in run T2. At most 4 worker processes on the shared 10-CPU machine. Python 3.11, NumPy 2.3, SymPy 1.14; C++ helpers compiled with Apple clang `-O3 -std=c++17` plus the `archived/include/bits/stdc++.h` shim (see `discovery/archived/PROVENANCE.txt`). Run without `python -O`.

## 4. Verification procedure

1. **Local checks inside discovery** (sandboxed by `lib/sandbox.py`: no file under `kit256/`, `m256/work/`, `addendum256/`, no certificate/log/result file can be opened). Every candidate is re-checked on the *actual* group, at every shift, with exact integer arithmetic before it is written to `runs/<RUN>/cands/N.json` (details in section 1).
2. **Reconstruction** `lib/reconstruct.py CAND.json OUT.packed` (+ `recon_later.py`, `recon_later2.py`, `recon_later3.py`) builds the full binary matrix in packed LSB-first row format. It installs `sandbox.install_recon`, which allows importing archived *code* (`.py`) but refuses to open any non-`.py` file under `kit256/`, `m256/work/`, `addendum256/`; it reads only the fresh candidate. Archived constructors that write packed files have their module-level output path `P` redirected into the run's own verify directory.
3. **Judging** `lib/judge.py`: `verifier/build/mhcheck FILE --packed N -m 256 --threads 2 --hist --json` and `verifier/mhcheck.py FILE --packed N -m 256 --engine numpy --hist --json`, rows **and** columns (never `--rows-only`). PASS iff both engines exit 0, their JSON reports agree (minus engine/file fields), each side has exactly `n(n-1)/2` pairs and passes mod 256, and the file has exactly `n*ceil(n/8)` bytes (the bit format fixes the alphabet to ±1; the checker rejects malformed length/padding). A search's SAT report alone is never counted. Negative control: the old M128 2876 witness FAILS (gcd 128, 882,088 failing pairs per side; `m256/repro/negative_control/result.json`).
4. **Comparison** (`campaign.py`, after the verdict): `identical` if the sha256 of the packed rows equals the archived witness's (`m256/reports/witnesses/results.jsonl`); else the archived witness is rebuilt by the kit's `build_witness.py` in the scratch copy and the row multisets are compared (`rowset-equal`), otherwise `different-valid`.

## 5. Orders and rediscovery level

<!-- ORDERS-TABLE -->
| order | round | level | fresh family that rediscovered it | vs archive | gcd rows/cols | run |
|---:|---:|:---:|---|---|---|---|
| 5884 | 12 | iv | lexicographic inflation | different-valid | 256/256 | T2 |
| 7388 | 12 | iv | lexicographic inflation | different-valid | 256/256 | T2 |
| 7628 | 12 | iv | amicable inflation | identical | 256/256 | T2 |

Counts: 3 orders; level iv 3, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

The fresh 764 and 1244 seeds are different GS words from the archived ones (and were not checked as replacements elsewhere). `p ≡ 1 mod 256` and the weighing-matrix list are fixed bounds. Amicable inflation uses the archived `t=16`, `p=129` parameterisation.
