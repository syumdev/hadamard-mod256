# Weighted direct inflation with arbitrary seed corner (Round 10, order 20428)

## 1. Mathematical derivation

Round 10 README. Seed `H` of order `s` satisfying both row and column Grams, `t` even selected coordinates, corner `A` **arbitrary** binary (not orthogonal), `p ≡ 1 (mod 128)`, `R = I_t ⊗ 1_p`, `N = s + t(p-1) ≡ s (mod 256)`. `K` block-circulant on `Z_p` with block row sums `T = A + 128L`, `L` with even row and column sums. Constants and their complement split over `Z/256` (p odd); on constants `TT^T ≡ AA^T`, `T^TT ≡ A^TA`; on the complement require `KK^T = K^TK = sI`. Then both Grams of `H' = [[K, RB],[CR^T, D]]` are `NI (mod 256)`.

Construction: `F_i = E_i ⊗ U_i` (`i = 1..8`, octonion `E_i`, `U_i ∈ {I_2, H_2}`, weight `w_i = 1, 2`), at their active positions `F_i` times a symmetric group-circulant word `W_i`; inactive blocks `A_ij J_p`. On the sum-zero complement the Gram is `sum_i w_i W_iW_i^T`, so the scalar condition is
`sum_i w_i (C_i(0) - C_i(u)) ≡ s (mod 256)` for all `u ≠ 0`, each word sum `≡ 1 (mod 128)`. Archived instance: `s = 1996` (Paley II, q=997), `t = 16`, `p = 1153`, index 3.

## 2. Search space, constraints and algorithm

**Archived:** the eight terms come from `direct_weighted.py` (SciPy MILP), which imports `round8/search.py` (**missing** from the consolidated archive) and `round7/verify.py`; only `verify_direct_weighted.py --search` (corner: random 16 rows/row signs, greedy signed columns, `default_rng(20428)`, ≤ 10000 tries, success at attempt 81) is runnable, and it reads the terms from `weighted_direct_candidates.json`.

**Fresh (`fam_later.discover_weighted`):** for prime `p ≡ 1 (mod 128)`, `s = N - 16(p-1)` a Paley II order, `e | p-1`, `e ≤ 4`, classes symmetric under `x -> -x`: all `2^(e+1)` masks with sum `≡ 1 (mod 128)`, each with `w ∈ {1,2}` → term list; exhaustive meet-in-the-middle over multisets of 4 + 4 terms (`C(T+3,4)` per half) matching `s·1` per shift class with an even number of sum-129 terms; up to 24 solutions, sparsest coefficient support (fewest `w=2`) first. Each term set goes through the archived `factors` (coefficient identities), `search` (corner, rng 20428, 10000 tries) and `verify` (every local Gram entry in both orientations: `p·t·t` per side).

## 3. Dependencies, random seeds and execution limits

Corner RNG `default_rng(20428)` (in the archived source). NumPy, SymPy. Reconstruction: archived `verify_direct_weighted.verify(rec, True)` (streams packed rows) with `P` redirected.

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
| 20428 | 10 | iv | amicable inflation | different-valid | 256/256 | T2 |

Counts: 1 orders; level iv 1, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

The term search replaces the missing Round 8 pipeline; it found a different term set from the archive. Bounds `t=16`, Paley II seeds, `e ≤ 4` are fresh choices informed by the archived instance.
