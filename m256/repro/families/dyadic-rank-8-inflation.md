# Dyadic rank-8 inflation (Round 6)

## 1. Mathematical derivation

General inflation (UNIVERSAL256_PROOF.md §5.3, Lemma 4). Seed `H = [[A,B],[C,D]]` of order `s`, `HH^* ≡ λI (mod m)`, corner `A` of size `t`; `p > 0`, `R = I_t ⊗ 1_p`, patch `K` of order `tp`,
`H' = [[K, RB], [CR^T, D]]`, order `s' = s + t(p-1)`. Sufficient (mod m):
`KK^* ≡ λI + R(AA^* - λI)R^T`, `(KR - RA)C^* ≡ 0`, `(p-1)CC^* ≡ 0`.
Binary case `m=256`, `λ=s`, even `s,t`, `p ≡ 1 (mod 128)`: `s' ≡ s`, the third condition holds because `CC^T` is even, and the second holds if every row of `(KR-RA)/128` has even coordinate sum (entries of `C` are odd).

`H_1 = [1]`, `H_{2h} = [[H_h, H_h], [-H_h^T, H_h^T]]`: `H_h H_h^T = hI`, `H_h + H_h^T = 2I`; `S_h = H_h - I` is skew with `S_h S_h^T = (h-1)I`. With `t = 2h` and binary group circulants `W, V, Z` (`V, Z` symmetric) on a group of odd order `p ≡ 1 (mod 128)`:
```
K = [[H_h ⊗ W,          S_h ⊗ V + I_h ⊗ Z],
     [S_h ⊗ V - I_h ⊗ Z, H_h^T ⊗ W^T     ]]
```
is binary (supports partition), the cross Gram vanishes, and both diagonal Gram blocks are `I_h ⊗ (h WW^T + (h-1) VV^T + ZZ^T)`. Conditions: weighted correlation `h C_W + (h-1) C_V + C_Z ≡ t - s (mod 256)` at every nonzero shift; sums of `W,V,Z` in `{1,129}` with `V,Z` equal residues (row parity of `KR - RA` even). The `H_t` corner (`t = 8`) is **not** automatic and must be found in the seed.

## 2. Search space, constraints and algorithm

**Archived:** `r6/dyadic_search.py` (reads earlier-stage output files; h=4, p=129 = 3·43 found masks (23,510,0)); larger-rank candidates were not certified for lack of seed corners.

**Fresh:** `fam_patch.one_step` with `t = 8`: `rediscover.dyadic_find` hashes `h·C_W` signatures and enumerates symmetric `V, Z` pairs with equal sum residue for target `8 - s`. Up to 4 candidates are kept because the `H_8` corner may be absent; the reconstruction calls `seed_corner(paley(s), skew(8))` and fails (recorded RECON_FAIL) if no corner exists, after which the next candidate is tried.

Local catalog routines `table`, `catalog`, `pair_find`, `dyadic_find`, `seed` come from the addendum's `rediscover.py`, copied unchanged to `discovery/archived/rediscover.py`; `lib/fam_patch.py` only changes the enumeration order so that every hit within bounds is yielded. `catalog(a,b)` enumerates all 512 masks on `F_a x F_b` (9 quadratic-character categories) and keeps one mask per `(sum mod 256, nonzero-shift correlation vector mod 256)` with sum in `{1,129}`, plus the symmetric subset. Correlations are computed from closed-form class counts: for `u ≠ 0` with `c = chi(u)`, `nc = chi(-u)`, the count for nonzero classes `x,y` is `(q-2-x·nc-y·c-xy)/4`; product counts are Kronecker products. Field factors: primes, or `q ∈ {9,25,27}` (what the Round 6 `group()` constructor implements).

## 3. Dependencies, random seeds and execution limits

No RNG. Reconstruction imports `m256/work/r6/dyadic_verify.py` (`patch`, `skew`: re-asserts sums, symmetry and the weighted correlation at every shift) and `verify.py`.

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
| 3004 | 6 | iv | dyadic rank-8 inflation | identical | 256/256 | T1 |
| 5308 | 6 | iv | dyadic rank-8 inflation | identical | 256/256 | T1 |

Counts: 2 orders; level iv 2, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

Only `t = 8` (h=4); higher dyadic ranks are not attempted (their corners are not certified). Corner absence makes a candidate fail, not the order.
