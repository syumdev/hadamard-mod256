# n = 2884: 2026-independent MH_256 witness

**Construction.** A direct Goethals–Seidel array on Z_721 (2884 = 4·721), certified by `checkGSN_sound`.

**Words.**
- Each word is constant on the orbits of H = <2> ≤ (Z/721)^*. |H| = 51 is odd, so −1 ∉ H.
- That gives 17 categories and 8 constraint classes.
- Masks: [47880, 32934, 35569, 1549]. Row sums: (103, 307, 101, 311).

**PAF.** The combined PAF at u ≠ 0 lies in {0, 256, 512}.

**Search.** Exhaustive over 2^17 with the 4-list code (rng seed 1); first hit. H = <11> found nothing in 100 iterations.

No 2026 data is read.

**Rebuild.**

```
cd agents/2884 && python3 gs721.py 2 1000000 100 1   # output renamed to gs_cyc_2884.json
cd m256/own2026 && python3 agents/2884/build2884.py wit/2884.packed && python3 agents/2884/verify2884.py
python3 agents/2884/gen_lean2884.py && (cd ../../lean && lake build Ind.D2884)
```

**sha256.**
- wit/2884.packed: 08cf4c72a4d7b8b74aa1f509c30bebe2c2ac9dba2ca4e1c53974ba448e790dc7
- wit/2884.cert.json: 95123f86c75cc5aeab5577aa60c90d1bcb2d06cc70775aaf821d8dbdd795b7e2
- gs_cyc_2884.json: d5c3d7c883881f7682ce1123f6bf73af56d7e928d88e278777989e1e5133cad2
- Ind/D2884.lean: 10665153c04dc1da3ef1100a760f07b59525a0a6c5c59ebcd24058ae596b0cf2

**Checks.**
- mhcheck, both engines (cpp and numpy), rows and columns, mod 256: PASS. gcd 256.
- lake build: OK.
- Axioms: standard ones plus native_decide.

(This report was written by the coordinator from the agent's returned text.)
