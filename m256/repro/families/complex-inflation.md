# Complex (fourth-root) inflation (Round 11)

## 1. Mathematical derivation

UNIVERSAL256_PROOF.md §5.4, Round 11 README. `U = X + iY` of order `s` with fourth-root entries; if `UU^* ≡ sI (mod 128)` then `[[X-Y, X+Y],[X+Y, Y-X]]` is binary with Gram twice the realification of `UU^*`, i.e. `MH_256(2s)`. Seed `U = C + iI`, `C` the symmetric conference matrix from `q = s-1` prime `≡ 1 (mod 4)`; `UU^* = sI` exactly. Lemma 4 at modulus 128, `t = 16`, `p = 65`, Gaussian patch with `KR = RT`, `T - A = 64L`, real and imaginary parts of `L` with even row/column sums, `KK^* ≡ sI + R(AA^* - sI)R^T`.

Coefficients: `P0 = (-X⊗I2 - Z⊗X)⊗H4`, `P1 = (J⊗I2 + Z⊗J)⊗H4`, `Z0 = (Z⊗Z)⊗I4`, `M0 = P0 - Z0 + iI16` (`M0M0^* = 10I`), `N = iP1` (`NN^* = 8I`, `M0N^* + NM0^* = 0`). A correction `F` on positions unused by `M0, N` with `(M0+F)(M0+F)^* = 14I` and `(M0+F)N^* + N(M0+F)^* = 0`. On sum-zero directions the patch acts as `M ⊗ I + N ⊗ D` (lexicographic `D` on `Z_65`, `DD^T = 13I + 64(I_5⊗J_13) - 13J`), Gram `(14 + 8·13) I = 118 I (mod 128)`; so `s ≡ 118 (mod 128)`, order `2(s + 1024)`.

## 2. Search space, constraints and algorithm

**Archived:** `coefficient_csp.cpp < coeff_input.txt` (≤ 350 candidate rows per coefficient row incl. norm-4 single entries, pairwise compatibility, arc consistency, DFS ≤ 2e6 nodes) gives `coeff_solution.txt`; `verify_236.py --search` embeds the seed corner by a DFS (≤ 2e5 nodes). The generator of `coeff_input.txt` is not in the archive.

**Fresh (`fam_later.discover_complex`):** applicable iff `N` even, `s = N/2 - 1024 ≡ 118 (mod 128)`, `q = s-1` prime `≡ 1 mod 4`. `complex_coeff_input()` **regenerates** the CSP input from the formulas above — byte-identical to the archived `coeff_input.txt` (checked outside discovery) — and the archived `coefficient_csp.cpp` is run (solution cached as a fresh `coeff_solution.txt` in the run directory; it came out byte-identical to the archived solution). Then the archived `verify_236.run` performs the corner DFS and all local checks (phase admissibility, sign embedding, constant parity, every shift Gram in both orientations).

## 3. Dependencies, random seeds and execution limits

Deterministic (no RNG). NumPy, SymPy, C++17. Reconstruction: `verify_236.run(n, cert, True)` with `P` pointing at the verify directory (where the fresh coefficient file is written).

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
| 4076 | 11 | iv | complex inflation | identical | 256/256 | T2 |
| 7148 | 11 | iv | complex inflation | identical | 256/256 | T2 |

Counts: 2 orders; level iv 2, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

Fixed archived parameterisation (`t=16`, `p=65`, residue 118). Because the coefficient CSP and the corner DFS are deterministic and the input is identical, the fresh coefficients coincide with the archive's; this is a regeneration of the archived pipeline, not an independent coefficient construction.
