# Order 4844: 2026-independent MH_256 witness (PASS)

## Construction
Direct Goethals–Seidel array, single cyclic group, modulus 256 (classical GS, 1967; the proof's Lemma A
as certified by `GSCheck.checkGSN` / `checkGSN_sound`). No seed matrix, no inflation.
- 4844 = 4 · 1211, group Z_1211 (≅ Z_7 × Z_173).
- Four ±1 words constant on the orbits of the multiplier subgroup H = <16> ≤ (Z/1211)^*, |H| = 129
  (odd, so −1 ∉ H): 15 orbit categories, 7 constraint classes (orbits of <H, −1> on nonzero shifts).
- Masks (bit j set = −1 on category j of `independent2026/orbits.orbit_cats(1211, H)`): [10797, 3271, 10048, 9094].
- Row sums (85, 177, 517, −85). Combined PAF = 4·1211 at 0; at nonzero shifts 0 (1038 shifts) and 1792 = 7·256 (172 shifts).
- Search: all 2^15 orbit words, generalized-birthday 4-list search (`independent2026/fourlist.fourlist_hist`),
  hit on the first iteration. Why this works where earlier GS scans failed: with −1 ∉ H the freedom is
  4·15 = 60 bits against 7 classes × 6 bits = 42 bits of constraints (PAF sums are ≡ 0 mod 4).
- No 2026 matrix, kit word or ingredient is read (search code only builds orbits from Z_1211 arithmetic).

## Files
| file | sha256 |
|---|---|
| m256/own2026/wit/4844.packed (LSB-first, bit 1 = −1) | 754f0157ef2c99c4adaf78aacfa5958bd3cf887a8fe2daf04223606ba3a7995b |
| m256/own2026/wit/4844.cert.json | 49842c150b41974eba4276cf91527ec5d99ea72f4dcd5d527bedcdf568ec8863 |
| m256/own2026/agents/4844/gs_cyc_4844.json (search output, words literal) | c6ab5ef7a8c6d785fb46745961a84070b6cc211601b3ec68a69d3b7dab1ee581 |
| lean/Ind/D4844.lean | 692fe115d4b002771c2fc347a3003ce100ddbf1bf7ee15fd45c70533701bbce6 |

## Verification
- mhcheck C++ and numpy engines, `-m 256 -m 512 -m 0 --hist`, rows AND columns, all 11,729,746 pairs each:
  gcd 1792 on rows and on columns, mod 256 PASS, engines agree (`results.json`, `wit/4844.{cpp,numpy}.full.{json,log}`).
  (VERDICT FAIL / exit 1 is only from the extra moduli 512 and exact, as for every other own2026 witness.)
- Two-sided: HᵀH ≡ 4844 I (mod 256).
- Lean: `lake build Ind.D4844` succeeded (`lake_build_D4844.log`), theorem `Hadamard256.Ind.mh4844 : Hadamard128.MHExists 256 4844`
  via existing `checkGSN_sound`; `#print axioms`: propext, Classical.choice, Quot.sound,
  `check4844._native.native_decide.ax_1_1` (the native_decide axiom, same form as the project's other native checks). No sorry.
- Ind/Main.lean was NOT edited (per brief); integrating mh4844 into `universal256_ind_of` is left to the coordinator.

## Rebuild (deterministic)
```
cd m256/own2026
python3 agents/4844/gs1211.py 16 40000 200 1        # search (rng seed 1) -> gs_orbit_4844.json (renamed gs_cyc_4844.json)
python3 agents/4844/build4844.py wit/4844.packed    # regenerates words from masks, rechecks PAF, writes packed (sha above)
python3 agents/4844/verify4844.py                    # both engines, rows+cols -> agents/4844/results.json
python3 agents/4844/gen_lean4844.py && (cd ../../lean && lake build Ind.D4844)
```
(Run the search from agents/4844 as cwd; build/verify/lake under the BIG and LEAN locks.)
