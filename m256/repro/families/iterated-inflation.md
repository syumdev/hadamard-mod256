# Iterated (chain) inflation (Round 6)

## 1. Mathematical derivation

General inflation (UNIVERSAL256_PROOF.md §5.3, Lemma 4). Seed `H = [[A,B],[C,D]]` of order `s`, `HH^* ≡ λI (mod m)`, corner `A` of size `t`; `p > 0`, `R = I_t ⊗ 1_p`, patch `K` of order `tp`,
`H' = [[K, RB], [CR^T, D]]`, order `s' = s + t(p-1)`. Sufficient (mod m):
`KK^* ≡ λI + R(AA^* - λI)R^T`, `(KR - RA)C^* ≡ 0`, `(p-1)CC^* ≡ 0`.
Binary case `m=256`, `λ=s`, even `s,t`, `p ≡ 1 (mod 128)`: `s' ≡ s`, the third condition holds because `CC^T` is even, and the second holds if every row of `(KR-RA)/128` has even coordinate sum (entries of `C` are odd).

A patched matrix of order `s + t_1(p_1-1)` is again an `MH_256` matrix of the same residue, so a second patch can be applied. After a step, the `t` rows/columns with group coordinate 0 in `K` form an exact `H_t`-equivalent corner; this is checked on the small coefficient matrix (`verify_chains.local_corner`) and the corner is moved to the front (`verify_chains.expand`). Target `N = s + t_1(p_1-1) + t_2(p_2-1)`.

## 2. Search space, constraints and algorithm

**Archived:** `r6/closure.py` (reads `patch_catalog.json`), chains 6332 (4284 → 5308 → 6332, two dyadic steps p=129), 12476 (10428 → 11452 → 12476) and 21436 (1980 + two rank-4 steps p=3073, 1793); the two dyadic chains are constructed by hand in `verify_chains.main()`.

**Fresh (`fam_patch.two_step`, after all one-step options fail):** for each `t ∈ {4, 8}` and `p ≡ 1 (mod 128)` up to `min(4609, N/t)` the first factorization giving a local patch for residue `N mod 256` is a *step*; all ordered pairs of steps with `t_2 ≤ t_1` are tested for a Paley seed `s = N - t_1(p_1-1) - t_2(p_2-1)`. Up to 4 candidates kept (corner existence is decided at reconstruction).

Local catalog routines `table`, `catalog`, `pair_find`, `dyadic_find`, `seed` come from the addendum's `rediscover.py`, copied unchanged to `discovery/archived/rediscover.py`; `lib/fam_patch.py` only changes the enumeration order so that every hit within bounds is yielded. `catalog(a,b)` enumerates all 512 masks on `F_a x F_b` (9 quadratic-character categories) and keeps one mask per `(sum mod 256, nonzero-shift correlation vector mod 256)` with sum in `{1,129}`, plus the symmetric subset. Correlations are computed from closed-form class counts: for `u ≠ 0` with `c = chi(u)`, `nc = chi(-u)`, the count for nonzero classes `x,y` is `(q-2-x·nc-y·c-xy)/4`; product counts are Kronecker products. Field factors: primes, or `q ∈ {9,25,27}` (what the Round 6 `group()` constructor implements).

## 3. Dependencies, random seeds and execution limits

No RNG. Reconstruction imports `m256/work/r6/verify_chains.py` (`local_corner`, `expand`) with `verify.py` and `dyadic_verify.py`.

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
| 6332 | 6 | iv | iterated inflation | identical | 256/256 | T1 |
| 12476 | 6 | iv | iterated inflation | different-valid | 256/256 | T1 |
| 21436 | 6 | iv | dyadic rank-8 inflation | different-valid | 256/256 | T1 |

Counts: 3 orders; level iv 3, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

Two steps only. The archived chains were partly hand-assembled; the fresh search enumerates chains automatically, so its chain (and matrix) can differ.
