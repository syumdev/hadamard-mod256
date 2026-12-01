# n = 2636: 2026-independent MH_256 witness (PASS)

## Construction

This is Lemma-4 inflation with a rank-4 Goethals–Seidel patch, the same route as the 2876 certificate (`rank4_of_hadamard`).

- **Order.** 2636 = 588 + 4·(513 − 1).
- **Seed.** Exact Paley I with q = 587, order 588 ≡ 76 (mod 256). The 4×4 corner F_4 comes from `exact_corner4`.
- **Group.** G = F_27 × F_19.
- **Words.**
  - Each word is constant on the orbits of H = (F_27^*)² × (F_19^*)², with |H| = 117. That gives 9 categories and 4 classes.
  - Masks: [154, 154, 0, 58]. Word sums: (1, 1, 513, 1).
- **Combined PAF.** It is ≡ 184 ≡ 4 − 588 (mod 256) at every nonzero shift.
- **Search.** `rank4f.py 184` with `four1.c`, an exhaustive 4-sum; the first subgroup tried gave a hit.

No 2026 data is read.

## Files (sha256)

- wit/2636.packed: d4f4d48aef345aa709034d7b2f94865db7df67c761363c2bdab5bbaf9324da7e
- wit/2636.cert.json: fa90104b1e4d30273f29cdd03e9918fb73b6c29da99e83421911bfb00972b173
- agents/2636/patch_2636.json: 5e47c2cb2985e8b569b21efe9052be858cb35aed1d7e0ff16a9cece60fda7f4f
- Ind/D2636.lean: 20480c3c55d63215462469b6870a5f4a65d72983570ddd09dbdb5858f2657557

## Verification

- **mhcheck.** Both engines (cpp and numpy), rows and columns, all 3,472,930 pairs each: gcd 512, PASS mod 256, and the engines agree.
- **Lean.** `lake build Ind.D2636` returned rc = 0. It proves `Hadamard256.Ind.mh2636` via `rank4_of_hadamard` and `hadI 587 588`.
- **Axioms.** The standard ones plus native_decide; no sorry.
- **Reproducibility.** The rebuild is deterministic (two builds gave the same sha).

## Rebuild

```
cd m256/own2026/agents/2636 && cc -O2 -o four1 four1.c && python3 rank4f.py 184
cd ../.. && python3 agents/2636/build2636.py && python3 agents/2636/verify2636.py
python3 agents/2636/gen_lean2636.py && (cd ../../lean && lake build Ind.D2636)
```

## Failed routes

- **Plain GS on Z_659, index 14:** exhaustive, none. This also covers indices 2 and 7.
- **Plain GS on Z_659, index 94:** simulated annealing stalls.
- **Bordered GS on Z_658, |H| = 138 and 69:** exhaustive, none.
- **Rank-4 on Z_129 (seed 2124), |H| = 7, 14 and 21:** exhaustive, none.
- **Rank-4 on cyclic Z_513, |H| = 162, 81 and 54:** none.
- **Amicable:** at p = 513 it cannot reach residue 76 with t = 4. At p = 129 it needs a 20×20 corner in an order-76 seed.

(This report was written by the coordinator from the agent's returned text.)
