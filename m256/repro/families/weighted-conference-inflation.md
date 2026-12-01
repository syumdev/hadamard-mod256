# Weighted conference inflation (Round 9; Round 10 order 4348)

## 1. Mathematical derivation

UNIVERSAL256_PROOF.md §5.4, Round 9 README. A real symmetric conference matrix `C` of order `s` (zero diagonal, ±1 elsewhere) with `CC^T ≡ (s-1)I (mod 128)` gives the binary
```
[[C+I, C-I], [C-I, -C-I]]   with Gram 2 diag(C^2+I, C^2+I) ≡ 2sI (mod 256),
```
i.e. `MH_256(2s)`. Seed: `q = s-1` prime `≡ 1 (mod 4)`, `C = [[0, 1^T],[1, Q]]`, `Q_xy = chi(y-x)`, `Q^2 = qI - J` (`q = 125` via `GF(125) = F_5[x]/(x^3+x+1)`, Round 10). Apply Lemma 4 at modulus 128 with `λ = r = s-1`, `t = 32`, `p = 65`: replace `C` by `[[K, RB],[B^TR^T, D]]` with `K` symmetric, zero diagonal, ±1 elsewhere, `KR = R(A + 64L)`, `L` symmetric mod 2 with even row sums, `KK^T ≡ rI + R(AA^T - rI)R^T (mod 128)`. New order `2(s + 32·64)`.

Sparse weighted patch, `h = 16`: diagonal blocks `±(J-I)` (positive on the first half, negative on the second); on `Z_5 x Z_13 ≅ Z_65` the lexicographic characters `D_b` give symmetric words `W_b± = I ± D_b` with sum-zero Gram multipliers 12 (b=5) / 28 (b=13), `W_flip = 2I - J` multiplier 4; coefficients `F_i = E_i ⊗ U_i` (octonion `E_i`, `U_i ∈ {I_2, H_2}`, weight 1 or 2) on the `h×h` cross corner, inactive blocks `A_ij J`. On sum-zero directions `PP^T = (28·Σw_13 + 12·Σw_5 + 4·Σw_flip) I`; `layout(k)` picks the lightest weight assignment with `7Σw_13 + 3Σw_5 + Σw_flip ≡ k (mod 32)`, `k = ((s-2)/4) mod 32`. Only the active positions of the cross corner must match seed signs.

## 2. Search space, constraints and algorithm

**Archived:** `r9/weighted_conference.py --search`: `find_corner` picks 16 random rows (`default_rng(256)`) and greedily assigns 16 signed columns matching the active sign pattern `B`, up to 3000 tries (500 for 4348, which failed). Round 10 solved 4348 with `corner.cpp`, a CSP (32 variables = 16 rows + 16 columns, each an index and a sign; forward checking with bitsets, MRV, `mt19937(123)` tie-breaking; 36 nodes), whose input file `corner_input.txt` has no generator script in the archive.

**Fresh (`fam_later.discover_conference`):** applicable iff `N` even, `s = N/2 - 2048 ≥ 66`, `q = s-1` prime `≡ 1 mod 4` or `q = 125`, and `layout(k)` exists. Calls the archived `active`, `conference`, `find_corner` (tries 3000, rng 256) from `archived/conference_4348.py` (byte-identical copy of `r10/verify_4348.py`, a superset of the Round 9 script that also allows row signs); if no corner and `s ≤ 128` (bitset bound of corner.cpp), the CSP input is **regenerated** from `C` and `B` and the archived `corner.cpp` is run. The candidate is checked by `verify(rec, False)`: all `65·32·32` local Gram entries (mod 128), seed sign support, row-sum compatibility parity.

## 3. Dependencies, random seeds and execution limits

find_corner `default_rng(256)`, ≤ 3000 tries; corner.cpp `mt19937(123)` (in source). NumPy, SymPy, C++17. Reconstruction: same module, `verify(rec, True)` with `P` redirected (full symmetry, zero diagonal, binary checks before packing).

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
| 4348 | 10 | iv | weighted conference inflation | identical | 256/256 | T2 |
| 6652 | 9 | iv | weighted conference inflation | identical | 256/256 | T2 |
| 8156 | 9 | iv | weighted conference inflation | identical | 256/256 | T2 |
| 12532 | 9 | iv | cyclotomic GS | different-valid | 10496/10496 | T1 |
| 13556 | 9 | iv | weighted conference inflation | identical | 256/256 | T2 |

Counts: 5 orders; level iv 5, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

The regenerated CSP input for 4348 reproduces the archived corner certificate; the generator of the archived `corner_input.txt` itself is missing. Parameters `p=65, t=32` and the layout rule are fixed constants of the archived family, so target-only here means "within this archived parameterisation".
