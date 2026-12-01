# Eight-generator (octonion) inflation (Round 7)

## 1. Mathematical derivation

General inflation (UNIVERSAL256_PROOF.md §5.3, Lemma 4). Seed `H = [[A,B],[C,D]]` of order `s`, `HH^* ≡ λI (mod m)`, corner `A` of size `t`; `p > 0`, `R = I_t ⊗ 1_p`, patch `K` of order `tp`,
`H' = [[K, RB], [CR^T, D]]`, order `s' = s + t(p-1)`. Sufficient (mod m):
`KK^* ≡ λI + R(AA^* - λI)R^T`, `(KR - RA)C^* ≡ 0`, `(p-1)CC^* ≡ 0`.
Binary case `m=256`, `λ=s`, even `s,t`, `p ≡ 1 (mod 128)`: `s' ≡ s`, the third condition holds because `CC^T` is even, and the second holds if every row of `(KR-RA)/128` has even coordinate sum (entries of `C` are odd).

Round 7: `A` an exact Hadamard corner of size `t ∈ {4, 8}`; `E_0..E_{t-1}` signed permutation matrices with disjoint supports covering the `t×t` square, `E_iE_i^T = I`, `E_iE_j^T + E_jE_i^T = 0` (left multiplication by quaternion/octonion units via Cayley–Dickson; the identities are checked in `oct_verify.coeff`), `A = sum E_i`. With binary **symmetric** group circulants `W_i` on `p ≡ 1 (mod 128)`, sums `r_i ∈ {1,129}` with an even number equal to 129, and `sum_i W_iW_i^T ≡ sI + (t-s)J_p`, the patch `K = sum_i E_i ⊗ W_i` is binary and `KK^T = I_t ⊗ sum_i W_iW_i^T`.

## 2. Search space, constraints and algorithm

**Archived:** `r7/oct_search.py`: `t ∈ {4,8}`, `p` up to `max/4`, Paley seeds, symmetric 9-category masks with sums in `{1,129}`, catalog of `(parity, signature mod 64)` with ≤ 100 entries, then combinations with replacement of `h = t/2` words on each side matched against the target `(t - N - tp)/4 mod 64`.

**Fresh:** `fam_later.discover_octonion` re-implements the same meet-in-the-middle (`_oct_catalog` + combinations with replacement, ≤ 100 symmetric words) for `t = 8` then `t = 4`, `p ≡ 1 (mod 128)` up to `N/t`, Paley seeds via `rediscover.seed`, factorizations from `fam_patch.factorizations`. Per `(a,b)`: `C(|A|+h-1, h)` half-combinations (≤ 4.4e6 for |A|=100, h=4).

## 3. Dependencies, random seeds and execution limits

No RNG. Reconstruction imports `m256/work/r7/oct_verify.py` (code; `validate`: sums, symmetry, every product-group shift, explicit seed corner `A = sum E_i` found by `seed_corner`) with output path redirected.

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
| 10236 | 7 | iv | octonion inflation | identical | 256/256 | T2 |
| 10748 | 7 | iv | octonion inflation | identical | 256/256 | T2 |
| 11516 | 7 | iv | weighted conference inflation | different-valid | 256/256 | T2 |
| 14316 | 7 | iv | octonion inflation | identical | 256/256 | T2 |

Counts: 4 orders; level iv 4, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

Returns the first candidate; if its seed corner is missing the reconstruction fails and the order stays UNRESOLVED for this slot (no alternative enumeration yet).
