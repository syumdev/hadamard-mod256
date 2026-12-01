# M256 round 9: weighted conference inflation

Four independently constructed witnesses: 6652, 8156, 12532, 13556. All full row and column pair checks passed. Seven cases remain in the inherited 127-case reduction. No new published Hadamard solutions imported; classical explicit quadratic-character seed formulas are used. This is not a proof of universal M256 or a historical priority claim.

## Construction
Work modulo 128 on a symmetric conference matrix C of order s, diagonal zero, off-diagonal ±1, with C²=(s−1)I. The binary matrix [[C+I,C−I],[C−I,−C−I]] has Gram 2 diag(C²+I,C²+I), so is MH256(2s). For the seed q=s−1 prime, q=1 mod4, take C=[[0,1ᵀ],[1,Q]] with Q_xy=χ(y−x), χ the quadratic character (χ(0)=0). The exact autocorrelation identity of χ, checked by the script for every shift, gives Q²=qI−J and Q1=0.

Select t=32 distinct coordinates, with corner A and remaining blocks B,D. Set p=65, R=I_t⊗1_p, r=s−1 mod128. Replace C by C'=[[K,RB],[BᵀRᵀ,D]]. K is symmetric with zero diagonal and ±1 elsewhere. Sufficient conditions are KR=R(A+64L), L symmetric mod2 with even row sums, and KKᵀ=rI+R(AAᵀ−rI)Rᵀ, all congruences mod128. The cross Gram vanishes because LB is even (B entries ±1). The bottom Gram differs from the original by 64 BᵀB=0 mod128 since t is even. The top Gram follows from AAᵀ+BBᵀ=rI. New order is s+t(p−1) ≡s mod128. Doubling gives an increment of 4096.

## Sparse weighted patch
Separate the p-coordinate constant directions from their sum-zero complements (p is a unit mod128). Write t=2h, h=16. Use ±(J−I) on the diagonal, positive on the first half, negative on the second. Inactive off-diagonal blocks are A_ij J. On the sum-zero subspace the patch is [[−I,P],[Pᵀ,I]], so its square reduces to I+PPᵀ and I+PᵀP. On constants the action is T=A+64L. Since A mod2 is J+I and t even, AAᵀ=I mod2; L is symmetric with even row sums, so AL+LA=0 mod2. Thus T²=AAᵀ mod128, exactly the required constant-direction action rI+p(AAᵀ−rI).

On the group Z5×Z13, let D_b=S_a⊗J_b+I_a⊗S_b for ab=65 and b=5 or 13, S_q the zero-diagonal symmetric quadratic-character matrix. Multiplication yields D_b²=bI+(65−1)I_a⊗J_b−bJ. The symmetric binary matrices W_b±=I±D_b have row sum 1 and paired Gram 2(D_b²+I) ≡2(b+1)I−2bJ mod128. On sum-zero directions these give 12 or 28. W_flip=2I−J has row sum −63 and Gram multiplier 4 on sum-zero directions; constant blocks contribute zero.

Let E_i (i=1,...,8) be octonion left-multiplication coefficient matrices, with disjoint supports, signed permutation entries, and anti-amicability in both row and column orientations (the script checks these identities). Use F_i=E_i⊗U_i, U_i either I2 or H2. The U_i are symmetric and commute, with U_i²=w_i I, w_i=1 or 2. Thus cross terms cancel for commuting symmetric local generators. Assign each W_b± pair equal weights, and allow separate W_flip slots. Then on sum-zero directions P Pᵀ=PᵀP=(28 sum(w_13 pairs)+12 sum(w_5 pairs)+4 sum(w_flip))I. Add 1 for the diagonal blocks. The local row-sum defect L has even row sums because active pair slots contribute in pairs, while diagonal and inactive/flip blocks account for the remaining even number of slots. The script independently checks this parity and every local Gram entry, so the proof does not rely on heuristic sign matching. Sign support is required only on active positions in the h×h cross corner, not on the entire t×t corner. Each certificate lists exact seed indices and signs; permutation and sign conjugation preserve the conference identity.

Target | binary seed | r | pair-weight totals (13,5,flip)
---|---|---|---
6652 | 2556 | 125 | 4,1,0
8156 | 4060 | 109 | 3,2,0
12532 | 8436 | 121 | 4,0,2
13556 | 9460 | 121 | 4,0,2

## Replay
Requires Python 3, NumPy, SymPy, and a C++20 compiler. In this directory:

    python weighted_conference.py
    python weighted_conference.py --write-packed
    g++ -O3 -std=c++20 -march=native verify_packed.cpp -o verify_packed
    for n in 6652 8156 12532 13556; do
      ./verify_packed "$n" 256 "$n.rows.packed"
      ./verify_packed "$n" 256 "$n.columns.packed"
    done

The first command checks all local Gram and row-sum congruences and prime seed autocorrelations, no large matrices needed. The second materializes full binary matrices in packed orientations. Full replay checks exact integer inner products from XOR/popcount, not floating point. Packed output files are deliberately omitted from the archive; they are regenerated from the compact certificates. --order N limits replay to a single certificate. --search runs a bounded corner search rather than replay. Full verification logs were generated before the packaging refactor; replay.log confirms the standalone refactored verifier's local checks.

## Limits and failed directions
The fixed-sign incidence lift and small projective-design constructions did not close a case in this round. The sparse conference patch above is the successful alternative. The same patch has correct scalar parameters for 4348, but a bounded corner search of 500 attempts did not find compatible signs in the order-126 conference seed. This does not prove nonexistence. Other remaining cases require altered patch sizes, coefficients or seed structures. General derivations are informal, not Lean-certified. Earlier finite reduction and M128 existence inputs are inherited and not re-audited here.
