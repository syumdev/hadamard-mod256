# Classical seed rules used by the fresh searches

## 1. Mathematical derivation

All rules below are classical, stated in UNIVERSAL256_PROOF.md / Round 6 README, and constructed from formulas (never from saved matrices).

- **Quadratic character** of `F_q`: `chi(0)=0`, `chi = ±1` on squares/nonsquares; `Q_xy = chi(y-x)`, `QQ^T = qI - J`, `Q^T = chi(-1) Q`, zero row sums, periodic correlation −1 at nonzero shifts. Prime fields by Euler's criterion; `F_9, F_25` as `F_r[x]/(x^2-d)` with `d` a nonresidue, `F_27 = F_3[x]/(x^3-x+1)` (root-free cubic), `F_125 = F_5[x]/(x^3+x+1)`.
- **Paley I** (`q ≡ 3 mod 4` prime, `s = q+1`): `H = [[1, 1^T],[-1, I+Q]]`, exact Hadamard. **Paley II** (`q ≡ 1 mod 4` prime, `s = 2(q+1)`): conference `F = [[0, 1^T],[1, Q]]`, `FF^T = qI`, `H = [[F+I, F-I],[F-I, -F-I]]`. Seed test: `rediscover.seed(s)` / `solve.seed(s)` / `r6 verify.paley` (asserts primality, congruence, binary entries).
- **Conference matrices of order q+1** (`fam_lex.conference`): symmetric (`q ≡ 1`) or skew-type with first column −1 (`q ≡ 3 mod 4`); `B B^T = qI` checked.
- **Skew Sylvester** `H_1=[1]`, `H_{2h} = [[H_h,H_h],[-H_h^T,H_h^T]]`: `H_hH_h^T = hI`, `H_h + H_h^T = 2I`; `S_h = H_h - I` skew, `S_hS_h^T = (h-1)I`. Standard Sylvester `H_4`, `H_2` in the bordered and weighted families.
- **Corner existence for t ≤ 4.** Any exact Hadamard matrix of order ≥ 4: normalise four selected rows so the first is all +1; the frequency of each sign triple `(x,y,z)` on the other three rows is `(s + T·xyz)/8` (`T` the triple-product sum), so one parity class has all four patterns, an exact `H_4`-equivalent corner; `H_2` from two orthogonal rows. Larger corners (t = 8, octonion `sum E_i`, sparse patterns) are not assumed and are searched explicitly (`seed_corner`, `find_corner`, CSPs).
- **GS array** (UNIVERSAL256_PROOF.md §5.1): four commuting group circulants with reversal `R` assemble to `[[A,-BR,-CR,-DR],[BR,A,-D^TR,C^TR],[CR,D^TR,A,-B^TR],[DR,-C^TR,B^TR,A]]`; implemented by the copied `gs_stream` in `lib/reconstruct.py` (layout of the kit's `build_witness.py`).
- **Octonion/quaternion units**: Cayley–Dickson left multiplication matrices `E_i` with disjoint signed-permutation supports and `E_iE_j^T + E_jE_i^T = 2δ_ij I` (checked by the archived `coeff` functions at every use).

## 2. Search space, constraints and algorithm

Not a search family. Seeds are tried in the order fixed by each family (Paley I before Paley II). Classical published *sequence data* (e.g. the Turyn sequences behind the archived T59) is not part of these rules and is not used by target-only discovery.

## 3. Dependencies, random seeds and execution limits

Deterministic; SymPy primality.

Per-order wall-clock budgets of the fresh campaign (`lib/discover.py` defaults): cyclo 120 s, bordered 120 s, multigroup 1800 s (shared in-process catalog, built once per run and reused across orders), patch 300 s, cyclo_cpp 1200 s with 256 filtered.cpp trials per scheme; the later families (conference, octonion, lex, amicable, complex, weighted, quaternion) 600 s each in run T2. At most 4 worker processes on the shared 10-CPU machine. Python 3.11, NumPy 2.3, SymPy 1.14; C++ helpers compiled with Apple clang `-O3 -std=c++17` plus the `archived/include/bits/stdc++.h` shim (see `discovery/archived/PROVENANCE.txt`). Run without `python -O`.

## 4. Verification procedure

1. **Local checks inside discovery** (sandboxed by `lib/sandbox.py`: no file under `kit256/`, `m256/work/`, `addendum256/`, no certificate/log/result file can be opened). Every candidate is re-checked on the *actual* group, at every shift, with exact integer arithmetic before it is written to `runs/<RUN>/cands/N.json` (details in section 1).
2. **Reconstruction** `lib/reconstruct.py CAND.json OUT.packed` (+ `recon_later.py`, `recon_later2.py`, `recon_later3.py`) builds the full binary matrix in packed LSB-first row format. It installs `sandbox.install_recon`, which allows importing archived *code* (`.py`) but refuses to open any non-`.py` file under `kit256/`, `m256/work/`, `addendum256/`; it reads only the fresh candidate. Archived constructors that write packed files have their module-level output path `P` redirected into the run's own verify directory.
3. **Judging** `lib/judge.py`: `verifier/build/mhcheck FILE --packed N -m 256 --threads 2 --hist --json` and `verifier/mhcheck.py FILE --packed N -m 256 --engine numpy --hist --json`, rows **and** columns (never `--rows-only`). PASS iff both engines exit 0, their JSON reports agree (minus engine/file fields), each side has exactly `n(n-1)/2` pairs and passes mod 256, and the file has exactly `n*ceil(n/8)` bytes (the bit format fixes the alphabet to ±1; the checker rejects malformed length/padding). A search's SAT report alone is never counted. Negative control: the old M128 2876 witness FAILS (gcd 128, 882,088 failing pairs per side; `m256/repro/negative_control/result.json`).
4. **Comparison** (`campaign.py`, after the verdict): `identical` if the sha256 of the packed rows equals the archived witness's (`m256/reports/witnesses/results.jsonl`); else the archived witness is rebuilt by the kit's `build_witness.py` in the scratch copy and the row multisets are compared (`rowset-equal`), otherwise `different-valid`.

## 5. Orders and rediscovery level

Used as seeds by the inflation families; see each family file.

<!-- ORDERS-TABLE -->

## 6. Honest limits

Only prime-field Paley seeds are used (no prime-power Paley, no Williamson/Cooper–Wallis). The 852 classical ordinary inputs of the ledger are outside this campaign.
