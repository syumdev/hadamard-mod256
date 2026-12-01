# n = 716: 2026-independent MH_256 witness

**Construction.** 716 = 4 + 4·178, built as a four-row bordered Goethals–Seidel array (`Hadamard256.bordered`) over Z_2 × Z_89, with index x1·89 + x2. Lean certifies it with `Hadamard256.L4.checkBord_sound 716 2 89`.

**Search.**
- The words are constant on the orbits of H = <3^4> ≤ (Z/89)^*, with |H| = 22. That gives 10 bits per word and 9 shift classes.
- An exhaustive meet-in-the-middle search (`bord_orbit.py 22`) takes its first hit.
- The combined PAF at every u ≠ 0 lies in {−260, −4, 252}, all ≡ −4 (mod 256). The word sums are (2, 0, 0, 0).

**Negative results.**
- |H| = 44: no solution.
- Plain Z_179 with |H| = 89: 0 of 2^12 (`gs179_orbit.py`).

No 2026 data is read.

**Rebuild.** Fully deterministic:

```
cd m256/own2026/agents/716 && python3 bord_orbit.py 22
cd ../.. && python3 agents/716/build716.py && python3 agents/716/verify716.py
cd ../../lean && lake build Ind.D716
```

**sha256.**
- 716.packed: 3f8e279fec05381590d74a98cb6c4aad65427f9d543d2dfec013be569fba297d
- 716.cert.json: 56025b52635f0751a2b6fa7f73f61893b27231d0bb506f051cb5541cf564ad7e
- Ind/D716.lean: 86156ecc26fb9a780014bfdad663fa7d5fd10fd6dad8de1c94a1c35a87d20e91
- bord_k22.json: 1a40467181520941159502acfecdd70b19e3534eb5b658fbf17bfbaa408f55ee

**Checks.**
- mhcheck, both engines (cpp and numpy), rows and columns, mod 256: PASS. gcd 256, 255970 pairs, and the two engines agree.
- lake build: rc = 0.
- Axioms: propext, Classical.choice, Quot.sound, and check716's native_decide.

(This report was written by the coordinator from the agent's returned text. The agent's own write was refused.)
