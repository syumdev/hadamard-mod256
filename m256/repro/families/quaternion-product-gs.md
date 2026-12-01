# Quaternion product GS (Round 3)

## 1. Mathematical derivation

Round 3 README / UNIVERSAL256_PROOF.md §5.1. `L = pq`, `gcd(p,q)=1`. `T(x)` is a signed coordinate quaternion (±1, ±i, ±j, ±k) on `Z_p`; `W(y)` has four ±1 coefficients on `Z_q`; `S(x,y) = T(x)W(y)` has four binary coefficients (CRT to `Z_L`). With `A(t) = sum_x conj(T(x+t))T(x) = a0(t)+a(t)` and `B(u) = sum_y W(y)conj(W(y+u)) = b0(u)+b(u)`:
`C_S(t,u) = Re(A(t)B(u)) = a0(t)b0(u) - a(t)·b(u)`, `A(0)=p`, `B(0)=4q`.
Hence (p,q odd) zero combined autocorrelation mod 256 iff
`a0(t) ≡ 0 (mod 64)`, `b0(u) ≡ 0 (mod 256)`, `a(t)·b(u) ≡ 0 (mod 256)` for all `t,u ≠ 0`. The GS array then gives order `4pq`.

## 2. Search space, constraints and algorithm

**Archived:** 10132 = 4·17·149: `T17` from `target_t.cpp` (`./target_t 17 1 0 1 20000`: simulated annealing over 8^17 one-hot sequences minimising scalar correlation plus the projection of the imaginary defects on `v=(1,0,1)`, `mt19937(256)`); `W149` masks (2,14,0,14) at index 4 from an orbit-mask search whose driver is not identified. 45548 = 4·59·193: `T59` interleaved from published length-15 Turyn sequences (SageMath `t_sequences.py`), `W193` = three all-ones words and one with the zero entry negated (symmetric, `b=0`, `b0 = 768`).

**Fresh:** `fam_later.discover_quat`: for every split `L=pq`, `3 <= p <= 63` (target_t array bound), `q` prime, `gcd=1`; for `e | q-1`, `e <= 5`; for 9 projection directions `v ∈ {(1,0,1),(1,0,-1),(0,1,0),(1,1,0),(1,-1,0),(0,1,1),(0,1,-1),(1,0,0),(0,0,1)}`:
- `_w_quads`: exhaustive over ordered 4-tuples of the `2^(e+1)` masks (≤ 2^24 for e=5) with `b0 ≡ 0` and every `b(u)` parallel to `v` (so `a·b = 0` exactly), first 4 kept;
- `_quat_T`: archived `target_t p v budget=20000` (rng 256) for `a0 = 0` and `a·v = 0`;
- full product check (`product.quat_corr`, `scalar_corr` at every shift of `Z_L`).
Reconstruction: `product.make` + `gs_stream`.

## 3. Dependencies, random seeds and execution limits

target_t RNG `mt19937(256)` (in source), budget 20000 trials × 20000 annealing steps. NumPy, SymPy, C++17.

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
| 10132 | 3 | iv | quaternion product GS | different-valid | 4352/4352 | T2 |
| 45548 | 3 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |

Counts: 2 orders; level iv 2, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

45548 needs a length-59 signed-unit sequence with exactly zero periodic scalar correlation. Annealing with `target_t 59 0 0 0` (rng 256) reached energy 9 and no solution: 3000 trials in about 10 s, and a second run with a 400000-trial budget that was stopped manually after about 25 min because it was not improving. So the fresh code does not reproduce T59 by search, and the published Turyn data was not used. 45548 was rediscovered target-only by a *different* family, rank-2/4 inflation (see the table). The archive's W149 driver was not identified, so the fresh W search is a reimplementation.
