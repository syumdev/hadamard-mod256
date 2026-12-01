# Multigroup Goethals–Seidel (Round 1)

## 1. Mathematical derivation

UNIVERSAL256_PROOF.md §5.1 and the Round 1 README. Let `L = n/4 = sum_a m_a` over copies of local cyclic groups `Z_{m_a}`. Copy `a` carries four binary words with row sums `r_a` (a 4-vector) and combined autocorrelation `C_a`. `A_i` has diagonal blocks `circ(w_{a,i})` and all other blocks all-ones; `R` is blockwise inversion. Sufficient conditions mod 256, for all distinct copies `a,b`:
1. `C_a(u) ≡ 4(m_a - L)` for every nonzero shift `u`;
2. `r_a - r_b` is a constant vector;
3. `sum(r_a) + sum(r_b) + 4(L - m_a - m_b) ≡ 0`.
Then the `A_i` commute pairwise and with their transposes mod 256, `sum A_i A_i^T ≡ 4L I`, and the GS array gives `MH_256(4L)`. For ≥ 3 copies the conditions are also necessary (Round 1 difference-family criterion).

Fresh reformulation (`lib/fam_multigroup.py` docstring, proved there): with `u_a = r_a - m_a·1 (mod 256)`, conditions 2–3 hold whenever
**(K)** all `u_a` coincide up to adding a multiple of `64·(1,1,1,1)`, and `sum(u_a) ≡ -2L (mod 128)`.
(Proof: (2) gives `r_a-r_b = (m_a-m_b+64j)1`; then `sum r_a + sum r_b ≡ 2 sum u_a + 4(m_a+m_b)` since `4·64j ≡ 0`, and `2 sum u_a ≡ -4L`.) Condition 1 fixes `L ≡ m_a - c_a/4 (mod 64)` where `c_a` is the constant. Word negation (`r -> -r`, `u -> -u-2m`) and permutation preserve (1); the *key* of a local quadruple is the translation-minimal sorted `u`-vector of a representative satisfying the sum condition, packed into 32 bits.

## 2. Search space, constraints and algorithm

**Archived:** none. The README describes enumerating sign masks on multiplicative-orbit partitions, matching pairs of autocorrelation vectors and additive reachability over a catalog; Round 2's README states that the earlier catalogs and full search executables are external to the package. Only `r1/mod256_research/verify.py` (verifier) is archived.

**Fresh (reimplementation from the equations), `fam_multigroup.discover`:**
- Local schemes (`group_schemes`): every prime `q <= min(L,12000)` with every `e | q-1`, `e+1 <= 11` categories, and every two-prime CRT product `ab <= min(L,12000)` with `(e+1)(f+1) <= 9`.
- Per scheme (`local_quads`, cached in-process for the whole run): `2^(k-1)` zero-fixed masks, deduplicated by `(r mod 256, corr mod 256)`; all `S(S+1)/2` pairs; pair correlation sums grouped by *shape* (vector minus its first coordinate); a shape `s` matched with shape `-s` gives a constant 4-sum `c`. Distinct `(c, r1..r4 mod 256)` quadruples are kept, capped at 400,000 per scheme (cap hits are counted; a capped negative is inconclusive).
- Per target (`keys_for`): quadruples with `L ≡ m - c/4 (mod 64)`, all 16 negation patterns, sum condition, 4 translations → keys.
- Keys of all schemes are merged; inside each key class an unbounded coin problem `sum count_m · m = L` is solved (`coin`: a single size dividing `L` first, else DP). The first solution is turned into concrete masks (negations applied, words ordered by the canonical key orientation).
- `check_local` re-verifies (1)–(3) on the actual words at every shift and for every pair of copies.
Single-group solutions (count 1, `m = L`) are allowed and coincide with the cyclotomic family.

## 3. Dependencies, random seeds and execution limits

No RNG; deterministic enumeration order (primes ascending, then products). NumPy, SymPy. The catalog for all schemes up to ~11,200 takes tens of minutes and is built once per discovery process.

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
| 6876 | 1 | iv | multigroup GS | different-valid | 1280/1280 | T1 |
| 7572 | 1 | iv | cyclotomic GS | different-valid | 5888/5888 | T1 |
| 10196 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 10484 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 10684 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 10708 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 10964 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 11156 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 11188 | 1 | iv | cyclotomic GS | different-valid | 2560/2560 | T1 |
| 11196 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 11212 | 1 | iv | cyclotomic GS | different-valid | 4352/4352 | T1 |
| 11668 | 1 | iv | cyclotomic GS | different-valid | 9472/9472 | T1 |
| 11708 | 1 | iv | multigroup GS | different-valid | 1024/1024 | T1 |
| 11756 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 11996 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 13012 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 13460 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 13492 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 14044 | 1 | iv | cyclotomic GS | different-valid | 8192/8192 | T1 |
| 14228 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 14516 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 14524 | 1 | iv | cyclotomic GS | different-valid | 2816/2816 | T1 |
| 14548 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 14556 | 1 | iv | cyclotomic GS | different-valid | 6656/6656 | T1 |
| 14804 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 15068 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 15284 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 15596 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 15836 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 15852 | 1 | iv | cyclotomic GS | different-valid | 12288/12288 | T1 |
| 16052 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 16084 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 16532 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 16564 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 16572 | 1 | iv | cyclotomic GS | different-valid | 8960/8960 | T1 |
| 17372 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 17588 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 17620 | 1 | iv | multigroup GS | different-valid | 512/512 | T1 |
| 18356 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 18388 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 18668 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 18892 | 1 | iv | cyclotomic GS | identical | 11008/11008 | T1 |
| 20204 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 20684 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 20924 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 21940 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 25324 | 1 | iv | multigroup GS | different-valid | 512/512 | T1 |
| 29676 | 1 | iv | cyclotomic GS | identical | 23040/23040 | T1 |
| 34796 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 35564 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 39404 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 41708 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |
| 44524 | 1 | iv | cyclotomic GS | different-valid | 256/256 | T1 |
| 44780 | 1 | iv | multigroup GS | different-valid | 256/256 | T1 |

Counts: 54 orders; level iv 54, level iii 0, not rediscovered (level ii only) 0.  Generated by make_summary.py.
<!-- /ORDERS-TABLE -->

Levels: (i) certificate verification and (ii) reconstruction from the archived certificate are done for all 151 orders (`m256/reports/witnesses`); (iii) guided rediscovery = family/parameters supplied by a human from the archive, the search finds a valid witness; (iv) target-only = only N is given, the fixed portfolio of `lib/discover.py` picks family and parameters within documented bounds.

## 6. Honest limits

This is not a historical replay: the Round 1 discovery driver and catalogs are missing, so every multigroup rediscovery is by the fresh implementation. The conditions are sufficient; for 1–2 copies they are not necessary, so the fresh search is not exhaustive there. Local schemes are restricted to cyclic groups (primes and coprime two-prime products) with the stated category bounds; failures are UNRESOLVED within those bounds.
