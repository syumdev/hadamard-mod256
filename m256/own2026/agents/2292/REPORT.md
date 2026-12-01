# Order 2292: 2026-independent MH_256 witness (PASS)

## Construction

This is a direct Goethals–Seidel array over a single cyclic group, modulus 256. It is the classical GS construction (1967), the proof's Lemma A, certified by `GSCheck.checkGSN` / `checkGSN_sound`. There is no seed matrix and no inflation; the route is the same as for order 4844.

- **Group.** 2292 = 4 · 573, and Z_573 ≅ Z_3 × Z_191.
- **Words.** Four ±1 words, constant on the orbits of H = <5> ≤ (Z/573)^*, with |H| = 38 and −1 ∉ H.
  - That gives 22 orbit categories and 11 constraint classes.
  - Masks: [873553, 240708, 1035420, 469750].
  - Row sums: (191, 41, −111, −225).
- **Combined PAF.** At nonzero shifts it is 0 (380 shifts), 512 (190) or 768 (2), all ≡ 0 (mod 256).
- **Search.** All 2^22 words give 1,048,930 distinct PAF vectors mod 256. A 4-list MITM (`mitm4.py`, rng seed 1) hit at iteration 3.
- **Provenance.** No 2026 data is read.

## Files

| file | sha256 |
|---|---|
| m256/own2026/wit/2292.packed | 27eca90133ffda1612c75c8457c45ff0f73149c4999cc94dbe2642dd303a6a2e |
| m256/own2026/wit/2292.cert.json | 7b1b903b21168d5d6625829995b1a4dce3194780b19e1c065cec6e53a793f436 |
| agents/2292/gs_cyc_2292.json | 6fe5e348730a75d5f02ee50e5c60addcbf310aed028a4facddcad2fcc6926054 |
| lean/Ind/D2292.lean | 68e9edb6b266e82f5343775236e3e14adcda6270b110be0a79679b55ab2480c0 |

## Verification

- **mhcheck.** Both engines (cpp and numpy), rows and columns, all 2,625,486 pairs each: gcd 256, PASS mod 256, and the engines agree.
- **Two-sided.** The column check gives HᵀH ≡ 2292·I (mod 256).
- **Lean.** `lake build Ind.D2292` returned rc = 0. It proves `Hadamard256.Ind.mh2292` via `checkGSN_sound`.
- **Axioms.** The standard ones plus native_decide; no sorry.

## Rebuild (deterministic)

    cd m256/own2026/agents/2292
    python3 distinct.py 573 5
    python3 mitm4.py paf_573_5.npz 0 300 1
    python3 extract.py
    cd ../.. && python3 agents/2292/build2292.py wit/2292.packed
    python3 agents/2292/verify2292.py
    python3 agents/2292/gen_lean2292.py && (cd ../../lean && lake build Ind.D2292)

## Other routes examined

- **Plain GS, H = <4>** (|H| = 95, 9 categories, 4 classes): exhaustive, no solution.
- **Plain GS, H = <25>**: sampled search, no hit. Not exhaustive.
- **Bordered GS, Z_572, H = <7>**: exhaustive, no solution.
- **p = 513:** only s = 244 with t = 4 is possible, and the row Gram is at most 112 < 244. Impossible.
- **Amicable at p = 129:** 11x + y ≡ 61 (mod 64) with x even forces x + y ≥ 21 > t. Impossible.
- **Conference/complex realification:** analysed only; not needed.

(This report was written by the coordinator from the agent's returned text.)
