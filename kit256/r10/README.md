# M256 round 10 — sparse weighted inflation

Two additional witnesses in the inherited 127-case ledger: 4348 and 20428. No new published solutions or existence catalogs were imported. The earlier finite reduction remains conditional on its inherited ordinary Hadamard inputs. The latest UMHT conversation reports nonsymmetric patch equations and a prime-chain length-extension result; only summaries were available, not the full prime-chain proof. No reliance on that theorem is claimed.

## 4348: joint signed corner embedding

Use the round-9 conference inflation with p=65, t=32, s=126, r=125. The exact conference seed is the quadratic-character matrix over GF(125), with a border. Its Gram is exactly 125 I (also checked independently). The new corner embedding is a constraint satisfaction problem with two sets of 16 variables: each variable selects a distinct seed index and sign. For each active cross-position, impose signed agreement with the sparse octonion coefficient pattern. Forward checking and minimum remaining domain selection finds a certificate in 36 recursive nodes (corner.log). Row and column sign changes are applied by congruence, preserving the conference identities. The supplied certificate passes all 65*32*32 local Gram checks; the full 4348-square binary matrix passes 9,450,378 pairs in each orientation.

## 20428: weighted direct inflation, arbitrary seed corner

Let H of order s be MH_256 with both row and column Grams, partition H=[A B; C D] with t even selected row and column coordinates. A is an arbitrary binary t-square corner, not necessarily a Hadamard matrix. Let p=1 mod128, R=I_t tensor 1_p, N=s+t(p-1)=s mod256. Construct H'=[K RB; C R^T D]. Suppose K is binary and block-circulant on a common group of order p. Write T for its block row-sum matrix (thus KR=RT, K^T R=RT^T). Assume T=A+128L mod256, with even row and column sums of L. The constant directions and their orthogonal complement split over Z/256 since p is odd. On constant directions, TT^T=AA^T and T^TT=A^TA mod256 since A reduces to J mod2 and L has even row and column sums. These equal the desired constant actions sI+p(AA^T-sI) and sI+p(A^TA-sI), because t and s are even. On the complement impose KK^T=K^TK=sI. Consequently the full local Gram conditions are KK^T=sI+R(AA^T-sI)R^T and K^TK=sI+R(A^TA-sI)R^T. Block multiplication gives the target row Gram: the top-left block uses AA^T+BB^T=sI, the cross block uses AC^T+BD^T=0 and 128LC^T=0 (even row sums of L), and the bottom differs from the seed by (p-1)CC^T=0 mod256 because t is even. The column Gram follows by the transposed argument using even column sums of L. This avoids any cancellation by a nonunit.

Construct K with active coefficient matrices F_i=E_i tensor U_i (i=1,...,8), where E_i are octonion left-multiplication signed permutation matrices with disjoint supports and both row and column anti-amicability; U_i is I2 or H2, with squared norm w_i=1 or 2. U_i commute and are symmetric, so the F_i remain anti-amicable, with norm w_i. At their active positions use F_i times a symmetric group-circulant binary word W_i. Inactive blocks are A_ij J_p; active signs are matched to A, but inactive signs are unconstrained. On the sum-zero complement all J_p terms vanish, and the cross terms cancel, yielding weighted local Gram sum_i w_i W_i W_i^T. Require this to equal sI on that complement, equivalently weighted autocorrelation difference C(0)-C(j)=s mod256 for each nonzero shift. Row and column parity is checked separately.

For 20428 take s=1996 (explicit Paley-II seed q=997), t=16, p=1153, p prime, primitive root 5, three multiplicative classes. Categories 0 for zero and 1+j for 5^(3k+j). Weights and sign masks: (1,4),(1,10),(1,10),(1,10),(2,8),(2,10),(2,14),(2,14). Word entry is 1-2*((mask>>category)&1). The actual row sums are 385,-383,-383,-383,385,-383,-1151,-1151. There are 12 active positions per coefficient row/column, 192 of 256 positions in total. The seed corner is genuinely nonorthogonal: 93 of 120 distinct row pairs have nonzero exact inner product. The joint sign matching certificate was found after 81 failed random row selections (zero-based attempt index 81). Weighted autocorrelation C(0)=12*1153=13836, with C(j)=5440 at 384 nonzero shifts and 5696 at 768 shifts. Both differences are 204 mod256, matching s. The verifier directly checks all 295168 local Gram entries in each orientation, including the actual corner (not merely the weighted formula). The full square is regenerated in packed row and column orientations.

## Nonsymmetric conference conversion

A further extension, motivated by the UMHT nonsymmetric patch equations, removes the symmetry requirement on a zero-diagonal, off-diagonal binary conference matrix C of order s. If CC^T=C^TC=(s-1)I mod128, the matrix [[C+I,C-I],[C^T-I,-C^T-I]] is binary and has row Gram 2 diag(CC^T+I,C^TC+I), and column Gram 2sI mod256. The cross row block cancels as (C+I)(C-I)-(C-I)(C+I)=0. This is a sufficient construction, not a solution of an additional order in this round.

## Replay

Python 3, NumPy, SymPy and C++20. From this folder:

    python verify_4348.py --write-packed
    python verify_direct_weighted.py --write
    g++ -O3 -std=c++20 -march=native verify_packed.cpp -o verify_packed
    for n in 4348 20428; do
      ./verify_packed "$n" 256 "$n.rows.packed"
      ./verify_packed "$n" 256 "$n.columns.packed"
    done

Packed matrices are not included; both verifiers regenerate them. For corner discovery, compile corner.cpp and run with corner_input.txt on stdin; for 20428 run verify_direct_weighted.py --search. Search logs and exploratory scripts are included; search_small.py, extend.py and direct_weighted.py depend on earlier research folders (round8/search.py and round7/verify.py), and on SciPy for MILP. These are not needed for certificate replay. Some exploratory searches used time limits, skipped large catalogs, and did not cover all possibilities. No candidate in those smaller conference searches was certified. Formal Lean verification and historical priority remain open.

Remaining five: 4076, 5884, 7148, 7388, 7628. Universal M256 is not yet proved.
