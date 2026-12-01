# Rank-2/4 inflation of Paley seeds (Round 6)

## 1. Mathematical derivation

General inflation (UNIVERSAL256_PROOF.md §5.3, Lemma 4). Seed `H = [[A,B],[C,D]]` of order `s`, `HH^* ≡ λI (mod m)`, corner `A` of size `t`; `p > 0`, `R = I_t ⊗ 1_p`, patch `K` of order `tp`,
`H' = [[K, RB], [CR^T, D]]`, order `s' = s + t(p-1)`. Sufficient (mod m):
`KK^* ≡ λI + R(AA^* - λI)R^T`, `(KR - RA)C^* ≡ 0`, `(p-1)CC^* ≡ 0`.
Binary case `m=256`, `λ=s`, even `s,t`, `p ≡ 1 (mod 128)`: `s' ≡ s`, the third condition holds because `CC^T` is even, and the second holds if every row of `(KR-RA)/128` has even coordinate sum (entries of `C` are odd).

Round 6 patch: `p = ab`, `a,b` odd prime powers, group `F_a x F_b`; words from 9-category masks; group circulants commute and the reversal intertwines them with their transposes. Rank 2: `K = [[W0, -W1 J0],[W1 J0, W0]]`; rank 4: the GS array. Then `KK^T = I_t ⊗ sum_i W_i W_i^T`. Conditions: combined nonzero-shift correlation `≡ t - s (mod 256)` and common word sum `r ∈ {1,129} (mod 256)`; then `KR = r·RA` and `AC^T` even, so `(KR-RA)C^T ≡ 0`. Seed corner: any exact Hadamard matrix of order ≥ 4 contains an `H_4`-equivalent corner (classical-seeds.md), so `t ≤ 4` needs no corner certificate (the reconstruction still finds it explicitly with `seed_corner`).

## 2. Search space, constraints and algorithm

**Archived:** `r6/patch_search.py`: for `p = 129, 257, ... ≤ max/2`, all factorizations into prime powers `a ≤ b`, `t ∈ {2,4}`, every residue; seeds `s = N - t(p-1)` Paley I/II with prime `q`.

**Fresh (`fam_patch.one_step`):** for `t = 2, 4, 8` (in that order), `p ≡ 1 (mod 128)` from 129 up to `(N-4)/t + 1`, `s = N - t(p-1)` a Paley I/II order (`rediscover.seed`), every admissible `(a,b)`: `pair_find` (t=2: complement lookup; t=4: pair-sum dictionary) for target `(t - s) mod 256`. Per `(a,b)`: 512 masks, ≤ 512 signatures, ≤ 131k pairs. First `t ≤ 4` candidate ends the slot. Search space per order: a few hundred `(t,p,a,b)` combinations.

Local catalog routines `table`, `catalog`, `pair_find`, `dyadic_find`, `seed` come from the addendum's `rediscover.py`, copied unchanged to `discovery/archived/rediscover.py`; `lib/fam_patch.py` only changes the enumeration order so that every hit within bounds is yielded. `catalog(a,b)` enumerates all 512 masks on `F_a x F_b` (9 quadratic-character categories) and keeps one mask per `(sum mod 256, nonzero-shift correlation vector mod 256)` with sum in `{1,129}`, plus the symmetric subset. Correlations are computed from closed-form class counts: for `u ≠ 0` with `c = chi(u)`, `nc = chi(-u)`, the count for nonzero classes `x,y` is `(q-2-x·nc-y·c-xy)/4`; product counts are Kronecker products. Field factors: primes, or `q ∈ {9,25,27}` (what the Round 6 `group()` constructor implements).

## 3. Dependencies, random seeds and execution limits

No RNG. NumPy, SymPy. Reconstruction imports `m256/work/r6/verify.py` (code only): `paley`, `seed_corner`, `words` (which re-asserts sums and the correlation at every actual product-group shift), `array`.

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
| 2876 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 7916 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 8380 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 8684 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 10172 | 6 | iv | rank-2/4 inflation | different-valid | 512/512 | T1 |
| 11452 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 12524 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 12988 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 14284 | 6 | iv | rank-2/4 inflation | different-valid | 1536/1536 | T1 |
| 14572 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 16316 | 6 | iv | rank-2/4 inflation | different-valid | 512/512 | T1 |
| 16876 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 17132 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 17612 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 18412 | 6 | iv | rank-2/4 inflation | identical | 1792/1792 | T1 |
| 20972 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 23276 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 24812 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 27116 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 27628 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 29164 | 6 | iv | rank-2/4 inflation | different-valid | 4096/4096 | T1 |
| 29420 | 6 | iv | rank-2/4 inflation | identical | 512/512 | T1 |
| 32236 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 32748 | 6 | iv | rank-2/4 inflation | identical | 1792/1792 | T1 |
| 33004 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 33260 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 36076 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 37612 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 37868 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 43244 | 6 | iv | rank-2/4 inflation | different-valid | 256/256 | T1 |
| 43756 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |
| 44012 | 6 | iv | rank-2/4 inflation | identical | 256/256 | T1 |

Counts: 32 orders; level iv 32, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

Only Paley seeds with prime `q` and fields implemented by the Round 6 constructor are searched. The rediscovered patch may differ from the archived one (different `p`, masks or seed), yielding a different but valid matrix. Dense reconstruction of the largest orders (~44k) needs several GB; they are built one at a time.
