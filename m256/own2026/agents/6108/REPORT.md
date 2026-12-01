# n = 6108: 2026-independent MH_256 witness (PASS)

## Construction

This is Lemma-4 inflation with the amicable lexicographic patch at p = 129, the same family as 1132, 1388, 1916 and 2148.

- **Order and seed.** 6108 = 2012 + 32·128, with seed Paley I q = 2011 (`kitI 2011`) and G = F_3 × F_43.
- **Pair.**
  - t = 32 and (x, y) = (4, 11), with MMᵀ = 48I, NNᵀ = 4I and MNᵀ = NMᵀ.
  - Every row has 4 X cells, 11 Y2 cells and 17 Y0 cells. The Gram is 176 + 44 = 220 ≡ 2012 (mod 256).
- **Doubling step (new).** This lifts any pair (t, x, y) to (2t, 2x, 2y + 1).
  - Start from our t = 8 pair (2, 5) and set K = H2⊗(M8⊕M8), N = H2⊗(N8⊕N8).
  - Find a signed permutation E on the zero cells of K with KEᵀ + EKᵀ = 0 and ENᵀ symmetric. CaDiCaL 3.1.0 did this (`satE.py`); its output is checked exactly afterwards.
  - Then M = K + 2E.
- **Corner.** The 32×32 corner in Paley I(2011), with 15 of 32 entries fixed per row, was found by `cpp/cornerdfs` (seed 3) and recorded in `corner_6108.json`.

No 2026 data is read.

## Checks

- **Builder.** Lemma-4 eq1 True, and the rows of L are even.
- **mhcheck.** Both engines (cpp and numpy), rows and columns, all 18,650,778 pairs: gcd 256, PASS mod 256, and the engines agree.
- **Lean.** `gen_lean_patch.py 6108` simulated `checkU` with 0 failures. `lake build Ind.D6108` passed, using `corner_select_gen`, `cpatch_step` and `kitI_isMH`.
- **Axioms.** The standard ones plus native_decide; no sorry.
- **Reproducibility.** The pair and the packed matrix rebuild with the same sha.

## sha256

- wit/6108.packed: 67f3b8a291fde15d78db179cf1c7a67fc7a161ef6ccfb853ffb7346559526375
- wit/6108.cert.json: 8bc51788a8a481213faa2524c984dafc93206f2239b738106d980d155b3536bd
- agents/6108/amicable_t32_x4_y11.json: 3a3a540409800ec86d73d5af0532ff6bb9df7eccaa74d4125ce0f19b001f1433
- agents/6108/corner_6108.json: 68b94fa8e9cafa323257bab9310f38cbc3092418a4d0d4ef520df4be9aabf062
- Ind/D6108.lean: a9379ea8e6fcfa6e070d66ecb8c735f9cf87a5667e98d5dee196df3c755276b0

## Rebuild (from m256/own2026)

```
(cd agents/6108 && ./make_pair.sh)
CORNER_FROM=agents/6108/corner_6108.json python3 build_amicable.py agents/6108/amicable_t32_x4_y11.json I 2011 6108 wit/6108.packed
python3 agents/6108/verify6108.py 6108
python3 gen_lean_patch.py 6108 && (cd ../../lean && lake build Ind.D6108)
```

## Routes tried first

- **Plain GS on Z_1527.** H = <16> and the order-254 subgroups: exhaustive, none.
- **Bordered GS on Z_2 × Z_763.** |H| = 108: none.
- **Rank-4.**
  - Z_129, F_27 × F_19 and Z_513: none.
  - One Z_3³ × Z_19 case was not exhaustive.
- **Amicable at p = 513.** Impossible.
- **t = 16.** SAT ran for 38 minutes unresolved, and the block ansätze are UNSAT.
- **Direct SAT at t = 32.** Unresolved before the doubling step solved it.

(This report was written by the coordinator from the agent's returned text.)
