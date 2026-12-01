# MH_256(9172): 2026-independent witness (DONE)

## Construction
Amicable lexicographic inflation (Lemma 4 + cpatch), at p = 513, G = F_27 x F_19 (b = 19).
- 9172 = 2004 + 14*512. Seed: exact Paley I, q = 2003 (order 2004). Corner t = 14.
- Blocks: X = M I + N D, Y2 = M I - (M/2) J, Y0 = A J (D = lexicographic skew character matrix).
- p = 1 mod 256, so DD^T = 19I - 19J (mod 256) and there is no 128-defect. Conditions: MM^T + 19 NN^T = 212 I, MN^T = NM^T.
  The Gram is coupled (off-diagonal (MM^T)_ij = -19 (NN^T)_ij is allowed). The separate version MM^T = 22I is impossible
  at order 14 (22 is not a sum of two squares). Per row: X = 10, Y2 = 3, Y0 = 1 (20*10 + 4*3 = 212).
- Pair: Z_7 two-circulant M = [[A,B],[-B*,A*]], N = [[C,E],[E*,-C*]]. Exhaustive MITM (pair513.py) gives 4 class pairs
  (1568 solutions). The first is used (deterministic).
- Corner: cpp/cornerdfs seed 3 (corner9172.py), 13 of 14 entries fixed per row in Paley I(2003). Recorded in corner_9172.json.

## sha256
- wit/9172.packed           078d88591b64fa5e22b7700093c17417da85c24fc2efabb4042552b1373df624
- wit/9172.cert.json        fecf56058d17e0696bd403bb067dd10575d085a3101dde298795a40f9397deaf
- lean/Ind/D9172.lean c94fd28eae4cb1846c070012b3df42ccecb6188f8fe9a640dc4c59b3737b3c31
- agents/9172/pair_t14.json 7d04163784235006c4bf5b44f3ccd5c6e05be5a17c2104c3e8ec4f84ad68a100
- agents/9172/corner_9172.json 09406e8b2477b31d6fd577d02666d6312c2c3e6be62d811546621a853db5a651

## Verification
- mhcheck cpp + numpy, rows + columns, all 42,058,206 pairs: gcd 256/256, PASS mod 256, engines agree (results.json).
- Builder local-criterion check: 0 failures. L rows are even. Lean checkU simulation: 0 failures.
- lake build Ind.D9172: OK (lake_D9172.log). #print axioms: propext, Classical.choice, Quot.sound plus D9172
  native_decide auxiliary axioms only (axioms_D9172.log). Uses the existing cpatch_step, corner_select_gen and kitI_isMH.

## Rebuild (from m256/own2026; deterministic, sha re-checked by a rebuild)
    python3 agents/9172/pair513.py agents/9172/pair_t14.json
    CORNER_FROM=agents/9172/corner_9172.json python3 agents/9172/build9172.py agents/9172/pair_t14.json wit/9172.packed
    python3 agents/9172/verify9172.py 9172
    python3 agents/9172/gen_lean_9172.py 9172 && (cd ../../lean && lake build Ind.D9172)
gen_lean_9172.py is a copy of gen_lean_patch.py whose amicable branch reads the group from cert "ab". The shared tool is unchanged.
