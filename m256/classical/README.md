# Classical (ordinary Hadamard) inputs of the M256 proof — explicit verification

Every one of the 852 base orders labelled `classical existence` in `../work/base_certificate_index.csv`
was given an explicit ±1 matrix, written as packed rows, and judged **only** by mhcheck
(`../../verifier`): exact Gram (`-m 0`), rows and columns, all pairs. A source or constructor is never
evidence; only the mhcheck verdict counts.

## Sources (by count of verified orders)

| Method | Orders | Notes |
|---|---:|---|
| Paley I / II (`construct.py`) | 466 | own GF(p^k) arithmetic, irreducible modulus checked exhaustively; streamed rows |
| math74.com PNG (`construct.py png`) | 261 | all non-Paley orders ≤ 10000; the archive cited by arXiv:2610.27175v2. PNG SHA-256 and URL recorded; recipes in `math74_recipes.json` |
| Cooper–Wallis, Turyn-type WT (`cw.py`) | 82 | T-matrices from Sage; WT((q+1)/2) built here from the Paley conference matrix on PG(1,q) (Turyn 1972) |
| Paley blocks × T-matrices (`pm.py`) | 40 | Seberry–Yamada (1990) Thm 4 applied to the 16 circulant blocks of Paley's matrix, q ≡ 3 mod 8 (route of Kumar, hadamard/PALEY_BLOCKS.md), then Goethals–Seidel |
| Cooper–Wallis, Sage WT | 2 | |
| Cooper–Wallis, Kumar WT(47) | 1 | 12220 = 4·65·47 |

T-matrices of orders 43, 109, 151, 163 (and the WT(47)) come from K. Kumar, github.com/vatskishan03/Hadamard @
d885022 (survey ref. [62]); copies in `ingredients/kumar_d885022/`. Every ingredient is re-checked exactly
before use (supports partition, Σ T Tᵀ = tI; WT amicable with Σ W Wᵀ = 4wI; Paley blocks circulant; Σ PAF of
the A_j over Z_t × Z_s). The final matrices are then checked by mhcheck regardless.

## Recent-announcement orders

668, 716, 892, 1132, 1244, 1388, 1676, 1772, 1916 (Alpöge–Voinov–Reynolds-Haertle, Aug 2026, cited by Egan et
al. v2) — provenance `recent announcement (math74)`. Each was decoded from the published math74 PNG and verified
exact by **both** engines; the packed matrices are kept in `recent_matrices/` with SHA-256 matching the
verified runs. GS words: 892, 1132, 1244 (cyclic, recipe G(A(p))). The other six (recipes G(B(n,k)): bordered
B-sequences / a stored matrix over a group) are not GS arrays of circulants in the cyclic or Z_a×Z_b sense
tested, so no words were extracted; their explicit matrices are kept instead.

## GS words (`gs_words/`)

216 orders: 176 extracted from math74 matrices with recipe `G(...)` (H equals the Sage-layout GS array of
the extracted words exactly, and Σ PAF = 0 off 0 checked), and 40 Paley-block orders (group Z_t × Z_s, cyclic by
CRT when gcd(t,s) = 1). 32 math74 `G(...)` orders did not match the circulant/Z_a×Z_b GS layout (B-sequence
bordered arrays, some T-sequence products); Paley orders and Cooper–Wallis orders have no GS words.

## Files

- `run.py` campaign (Paley, PNG, large); `numpy_pass.py` second engine for orders > 16000; `summarize.py`.
- `results.jsonl` (Paley + PNG), `results_cw.jsonl` (orders > 10000 non-Paley), `results_numpy.jsonl`
  (second-engine pass), `summary.json`.
- Engines: C++ popcount `--threads 4` for every order; Python numpy (float32 BLAS tiles) for every order
  ≤ 16000 in the main run, and for larger orders in `numpy_pass.py` (rebuild, identical SHA-256 required,
  both engines rerun, identical reports required).

## Status at hand-off

852/852 verified exact (rows and columns) by the C++ engine; 825 also by the numpy engine with identical
reports. The second-engine pass was stopped at its 2-hour background limit after order 35052; the 27 orders
from 35308 to 45804 listed in `summary.json` `cpp_only_orders` are verified by C++ only (resume with
`python3 numpy_pass.py`, which skips completed orders).
