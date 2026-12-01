# n = 2284: 2026-independent MH_256 witness (PASS)

## Construction

This is a direct Goethals–Seidel array on Z_571 (2284 = 4·571), certified by `GSCheck.checkGSN` / `checkGSN_sound`. There is no seed matrix and no inflation.

- **Words.**
  - Each word is constant on the orbits of H = <3^30> ≤ (Z/571)^*. |H| = 19 is odd, so −1 ∉ H.
  - That gives 31 orbits per word and 15 constraint classes.
  - Masks: [174964992, 249806556, 138465732, 222454544]. Bit j set means −1 on orbit j; orbit 0 is {0}, and orbits 1–30 are the cosets of H in order of first element.
  - Row sums: (191, −151, 229, 191).
- **Combined PAF.** 2284 at shift 0, and exactly 256 at every nonzero shift.

## Search

`wag571.c` is our own code: a one-level generalized-birthday (Wagner) search.

- **List.** 2^27 Gray-code words, with orbits 0, 28, 29 and 30 fixed to +1.
- **Target.** Using q = (PAF − 3)/4 mod 64, the target is Σq ≡ 61 (mod 64) in all 15 classes.
- **Split.** The search splits on 5 classes.
- **Result.** The rng seed 2 run hit on the first split value, at Gray indices 103071488, 94464587, 130043715 and 79814384. The hit was rechecked exactly by an O(L²) PAF.

No 2026 data is read.

## Files

| file | sha256 |
|---|---|
| m256/own2026/wit/2284.packed | d7e610ce4a78dc9df2edeab6af3873b0f99a7d2866efba7cab5c0fb69c3f3605 |
| m256/own2026/wit/2284.cert.json | b87debdf72925f666881c9c161fcffaeea18773ffc37a79ed24fb85027cec55d |
| agents/2284/gs_cyc_2284.json | 73c85239ea686cd2dadd70735c9862e5d7767d5a4c4a125f3c13d370ab98a9f3 |
| lean/Ind/D2284.lean | bc025f4272be69bbd5984a191bd2826fb729e9a6907848b1455f35aa68b7754d |

## Verification

- **mhcheck.** Both engines (cpp and numpy), rows and columns, all 2,607,186 pairs each: gcd 256, PASS mod 256, and the engines agree. The checker also exits 1 on the extra moduli 512 and exact, as for every other own2026 witness.
- **Two-sided.** HᵀH ≡ 2284·I (mod 256).
- **Lean.** `lake build Ind.D2284` returned rc = 0.
- **Axioms.** The standard ones plus native_decide; no sorry.
- **Reproducibility.** The build is deterministic.

## Rebuild

```
cd m256/own2026/agents/2284
python3 prep571.py 19 && cc -O3 -march=native -o wag571 wag571.c && ./run_wag.sh 2 6600   # ~2.6 GB
python3 build2284.py ../../wit/2284.packed && python3 verify2284.py
python3 gen_lean2284.py && (cd ../../../../lean && lake build Ind.D2284)
```

`gs_cyc_2284.json` was written from the HIT line by an inline snippet that was not saved. `build2284.py` reads the masks from it.

## Negative results

- **Ruled out by argument.**
  - Composition needs N ≥ 7956.
  - Amicable/lex patches at p = 129, 513 and 2049 cannot reach residue 236.
  - Any rank-2 patch at p = 129 is impossible.
  - Complex 2×2 inflation at p = 65 is impossible.
  - Within the complex M⊗I + N⊗D family, only t = 12 survives the arithmetic, and no pair for it was found.
- **Bounded searches, empty.**
  - Rank-4 patches at p = 129, 257, 385 and 513.
  - Rank-2 patches at p = 385, 513, 769 and 897.
  - Bordered GS on Z_570.
  - Multigroup Lemma A with 2–3 groups.
  - Plain GS with |H| = 285, 95 and 57, exhaustive.
  - Simulated annealing and tabu at |H| = 19, which stalled.

(This report was written by the coordinator from the agent's returned text.)
