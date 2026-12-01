# n = 6644: 2026-independent MH_256 witness

**Construction.** A direct Goethals–Seidel array on Z_1661 (6644 = 4·1661, 1661 = 11·151), certified by `checkGSN_sound`.

**Words.**
- Each word is constant on the orbits of H = <4,5> ≤ (Z/1661)^*. |H| = 375 is odd, so −1 ∉ H.
- That gives 9 orbit categories and 4 constraint classes.
- Masks: [0, 108, 152, 482]. Row sums: (1661, −139, 151, 591).

**PAF.** The combined PAF at u ≠ 0 lies in {1792, 2816, 3328}, all ≡ 0 (mod 256).

**Search.** `gs1661.py` is exhaustive and deterministic. It takes the first hit (c = 9). A second hit is saved in `gs1661_hit_14_150.json` and is unused.

No 2026 data is read.

**Rebuild.**

```
cd m256/own2026/agents/6644 && python3 gs1661.py 4 9
cd m256/own2026 && python3 agents/6644/build6644.py wit/6644.packed && python3 agents/6644/verify6644.py
python3 agents/6644/gen_lean6644.py && (cd ../../lean && lake build Ind.D6644)
```

**sha256.**
- wit/6644.packed: a68979620649209f1b16068f2642b4a9b9c54a4b0acdff659a429c0410424e3c
- wit/6644.cert.json: 7a7793a8fe0b7c6843cc21cb5f68f05cc3e35446832da4c7b59747ee500eec24
- gs_cyc_6644.json: 30afaa2dbcef5d54c9bad8cb1d5fe86cc9cbc6fbeb95c233166f5b2516b89ed8
- Ind/D6644.lean: 20ac40ffa2e3966bf0985a13b99874598190a8ab7ce5f27b1c9f9d18668b1c15

**Checks.**
- mhcheck, both engines (cpp and numpy), rows and columns, mod 256: PASS. gcd 256, 22,068,046 pairs per side.
- lake build: OK.
- Axioms: propext, Classical.choice, Quot.sound, and native_decide.

(This report was written by the coordinator from the agent's returned text.)
