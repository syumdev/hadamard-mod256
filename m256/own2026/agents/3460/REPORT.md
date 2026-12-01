# Order 3460: 2026-independent MH_256 witness (PASS)

## Construction
A direct Goethals–Seidel array over a single cyclic group at modulus 256 (classical GS, 1967; the proof's Lemma A,
certified by `GSCheck.checkGSN` / `checkGSN_sound`). It uses no seed matrix and no inflation.
- 3460 = 4 · 865, group Z_865 (≅ Z_5 × Z_173).
- The four ±1 words are constant on the orbits of the multiplier subgroup H = <14> ≤ (Z/865)^*, |H| = 86, −1 ∉ H.
  That gives 15 orbit categories and 8 constraint classes.
- Masks (bit j set = −1 on category j of `independent2026/orbits.orbit_cats(865, <14>)`): [4477, 2529, 14325, 13676].
- Row sums: (−169, 261, −431, −171).
- Combined PAF: 4·865 at shift 0. At nonzero shifts it is 0 (348 shifts), 256 (344 shifts) or 1280 (172 shifts).
- Search: all 2^15 orbit masks, 4-list search (`independent2026/gs_orbit.run`, `fourlist_hist`), rng seed 1. It hit on the first iteration.
- Other subgroups with −1 ∉ H that were tried: <11> (10 categories) and <13> (8 categories). Both exhaustive, no hit.
- Provenance: no 2026 matrix, kit word or ingredient is read. The orbits come only from Z_865 arithmetic.

## Files
| file | sha256 |
|---|---|
| m256/own2026/wit/3460.packed (LSB-first, bit 1 = −1) | a67331098911d00d96dc942481dfae9e1a06a82609b580158405fe28cb47a015 |
| m256/own2026/wit/3460.cert.json | e558758088e3dd3650046fa5869858221c7d7006d41bebd9be5e0e1fef55810e |
| m256/own2026/agents/3460/gs_cyc_3460.json (search output, words literal) | 32c44c805741b1f21a24b49af546a7fea40f8eab759b0d013c04c9072c69af25 |
| lean/Ind/D3460.lean | 5f40edf808d70b71e3827d298005623aa42c179696630a1c28f572ae85d34eab |

## Verification
- **mhcheck:** C++ and numpy engines, `-m 256 -m 512 -m 0 --hist`, rows AND columns, all 5,984,070 pairs each.
  - gcd is 256 on rows and on columns; mod 256 PASS; the two engines agree (`results.json`).
  - The VERDICT FAIL / exit 1 comes only from the extra moduli 512 and exact, as for every other own2026 witness.
- **Two-sided:** HᵀH ≡ 3460 I (mod 256), from the column check.
- **Lean:** `lake build Ind.D3460` succeeded (`lake_build_D3460.log`).
  - Theorem: `Hadamard256.Ind.mh3460 : Hadamard128.MHExists 256 3460`, via the existing `checkGSN_sound`.
  - `#print axioms`: propext, Classical.choice, Quot.sound, `check3460._native.native_decide.ax_1_1`.
  - No sorry.
- Ind/Main.lean was NOT edited. Integration is left to the coordinator.

## Rebuild (deterministic)
```
cd m256/own2026/agents/3460 && python3 gs865.py 14 40000 200 1      # search -> gs_orbit_3460.json (renamed gs_cyc_3460.json)
cd ../..   # back to m256/own2026
python3 agents/3460/build3460.py wit/3460.packed   # regenerates words from masks, rechecks PAF exactly, writes packed
python3 agents/3460/verify3460.py                   # both engines, rows+cols -> agents/3460/results.json
python3 agents/3460/gen_lean3460.py && (cd ../../lean && lake build Ind.D3460)
```

## Side notes (amicable route, abandoned once GS worked)
- `gdev.c` / `groups.py` ran an exhaustive group-developed search for the amicable pair at t = 20, (x, y) = (2, 11):
  M = Σ P_g ⊗ F_g with N = I ⊗ H2.
- Result: no pair over Z_10 or D_5.
- Equivalently, no symmetric T with T² = 23 I in the group-developed block form.
