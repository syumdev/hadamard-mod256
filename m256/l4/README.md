# Track L4: compact GS-type certificates for remaining classical orders

Lean project: `../../lean` (library `L4`, `L4Check`). Theorem
`Hadamard256.L4.l4_orders : ∀ n ∈ l4Orders, MHExists 256 n` (14 orders).

**Discharged (14):**
| Orders | Certificate | Checker |
|---|---|---|
| 14812, 16308, 26604, 45036 | four words on non-cyclic Z_t×Z_s (track C `gs_words`) | `checkAbel` |
| 92, 116, 156, 172 | Williamson W(m): first rows of the four circulant blocks of the math74 PNG (`williamson.py`) | `checkAbel` (t=1) |
| 668, 716, 1676, 1772, 2092, 2292 | B(n,1): four words from the GS part of the math74 PNG, PAF −4, sums (2,0,0,0) (`bordered.py`) | `checkBord` (L3 `bordered_isMH`) |

**Discharged as explicit matrices (8):** 1388, 1916, 2148, 2636 (B(n,3/5)), 3148 (MC), 3292, 3532, 8956 (Y).
The math74 matrix (exact; re-checked by `gen_dense.py`) is stored as hex-packed bits in
`lean/L4/Dense/X<n>.lean` and checked by `L4Check.checkHad` (all pairs i<j, Gram ≡ 0 mod 256;
diagonal = n is proved generically), sound by `checkHad_sound` (standard axioms). This replaces the
structural lemmas: no width-4k bordered lemma, Mathon-conference doubling or Yamada theorem was needed.
(For 3148 the structure was also confirmed: it is the interleaved Paley-II doubling of an exact symmetric
conference matrix of order 1574.) Data size about 33 MB of Lean source; 8956 alone is 20 MB and takes
822 s to check.

Theorem: `Hadamard256.L4.l4_all_orders : ∀ n ∈ l4AllOrders, MHExists 256 n` (22 orders).

**Not in scope:** the 22 G(T(k),…) orders (moved to track L6). `cw_search.py` notes: their
Baumert–Hall blocks are circulant, but the naive Cooper–Wallis recombination into GS words over
Z_t×Z_w had nonzero PAF.
