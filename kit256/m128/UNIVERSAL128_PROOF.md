# A constructive proof of the 128-modular Hadamard conjecture

**Status (26 November 2026):** independently constructed full order-2876 witness; all three non-catalog witnesses and all sixteen auxiliary couplings independently replayed with integer arithmetic. The universal argument below uses published ordinary Hadamard existence results, which have not themselves been independently reconstructed in this package. The proof has not yet been peer reviewed or formalized in Lean. No previously reported solution to order 2876 was imported. Historical priority for the construction or the universal theorem is not established.

## 1. Definitions and a multigroup Goethals–Seidel construction

Write MH_M(n) for an n-by-n matrix with entries in {+1,-1} and Gram matrix congruent to n I modulo M. Let m_1,...,m_b be positive integers, L=sum m_a. For each a let four binary words w_(a,i), i=1,...,4, have length m_a, row sums r_(a,i), and combined cyclic autocorrelation C_a(t)=sum_i sum_x w_(a,i)(x)w_(a,i)(x+t). Form four L-by-L matrices A_i whose diagonal blocks are the circulants [w_(a,i)(y-x)] and whose off-diagonal blocks are all +1. Suppose modulo M:

1. C_a(t)=4m_a-4L for every nonzero t in each cyclic group.
2. r_(a,i)-r_(b,i) is independent of i for each pair of groups a,b.
3. sum_i(r_(a,i)+r_(b,i))+4(L-m_a-m_b)=0 for all a≠b.

Then the four A_i commute pairwise and with one another's transposes modulo M. Indeed, inside each diagonal block their circulants commute and the off-block contributions to a product are identical. The difference in an off-diagonal block of A_i A_j versus A_j A_i is (r_(a,i)-r_(b,i))-(r_(a,j)-r_(b,j)), times the all-ones block. Transposing a generator changes neither its row/column sums nor its off-blocks. The same computation applies to transposed factors.

Moreover sum_i A_i A_i^T = 4L I (mod M): in a diagonal block the diagonal is 4L and off-diagonal entries are C_a(t)+4(L-m_a); in a cross block the value is precisely the left side of condition 3.

Let R be the block diagonal reversal permutation x -> -x on each cyclic group. Then R^2=I, R^T=R, R A_i R=A_i^T. Put A=A_1, B=A_2, C=A_3, D=A_4 and define

    H = [ A    -BR     -CR      -DR  ]
        [ BR    A      -D^T R    C^T R]
        [ CR    D^T R   A       -B^T R]
        [ DR   -C^T R   B^T R    A   ].

This is a binary square matrix. Its four diagonal Gram blocks equal 4L I modulo M, since A_i A_i^T=A_i^T A_i modulo M. The six upper off-diagonal blocks, in order 12,13,14,23,24,34, are respectively

    (AB-BA)R+CD-DC
    (AC-CA)R+DB-BD
    (AD-DA)R+BC-CB
    (AD^T-D^T A)R+BC^T-C^T B
    (C^T A-AC^T)R+BD^T-D^T B
    (AB^T-B^T A)R+CD^T-D^T C.

They vanish by the modular commutativity just proved; the lower blocks are their transposes. Hence H is MH_M(4L). The algebra is the usual Goethals–Seidel identity; the blockwise constant-correlation generator construction is our independently derived application of it, not a claim of new historical priority for the array itself.

## 2. An explicit certificate for MH_128(2876)

L=719=411+4*77. Use quadratic residue categories c_p(x)=0 for zero, 1 for a nonzero square, 2 for a nonsquare. On Z_(pq) use c(x)=3*c_p(x mod p)+c_q(x mod q). For a sign mask k define w_k(x)=1-2*((k >> c(x)) & 1).

For (p,q)=(3,137), use masks (510,163,17,73); for (7,11), use (486,416,121,292). Use the latter quartet on each of four length-77 groups.

The complete local certificates are:

| m | Four row sums | Nonzero shift combined autocorrelations (value: count) |
|---|---|---|
| 411 | (-409,1,273,405) | 816:2, 944:272, 1072:136 |
| 77 | (-39,-13,3,7) | -8:60, 120:16 |

The first row of autocorrelations is 48 mod128=4(411-719); the second is 120 mod128=4(77-719). The difference between the two row-sum vectors is (14,14,14,14) mod128. In either group type sum_i r_i-4m=34 mod128. Consequently the cross block condition is 2*34+4*719=2944=23*128. All three conditions of section 1 hold.

The eight masks determine every entry. `verify_2876_mod128.py` regenerates these sequences and the entire matrix without any search or input data and checks every local shift and all 4,134,250 distinct row pairs by exact bitcount arithmetic. `verify_packed.cpp` provides a separate C++ replay. The matrix does not pass mod256 (882,088 row pairs fail that stronger congruence).

## 3. A core composition lemma for d=1 or d=2

Let M be an even positive modulus. Let H_i be MH_M(n_i) with n_i≡N mod M, and suppose all H_i have been normalized so their top-left d-by-d block is A=H_d, with A symmetric and AA^T=dI (d=1 or 2). Partition

    H_i = [ A B_i ]
          [ C_i D_i ].

Let q_i=n_i-d, E_i=C_i A/d. For d=1, E_i has entries ±1; for d=2 every row of E_i is a signed coordinate vector. The identities below follow directly from the block Gram congruence of H_i:

    D_i D_i^T ≡ n_i I-d E_i E_i^T
    D_i B_i^T ≡ -d E_i
    B_i B_i^T ≡ q_i I.

Here E_i is an integer matrix defined using an exact division by d; no cancellation of d in a modular congruence is used.

Suppose P is a bd-by-bd matrix with zero d-by-d diagonal blocks, signed permutation off-diagonal blocks, P^T=-P and PP^T=(b-1)I. Let N=sum_i q_i. Define a new square matrix H with diagonal blocks D_i and off-diagonal blocks E_i P_ij B_j. It is binary because E_i rows and the rows of each P_ij are signed coordinate vectors. Its diagonal Gram block i is

    n_i I + (-d + sum_(k≠i) q_k) E_i E_i^T
    = n_i I + (N-n_i) E_i E_i^T ≡ N I.

Its cross Gram block (i,j) is

    E_i [-d(P_ij+P_ji^T)+sum_(k≠i,j) q_k P_ik P_jk^T] E_j^T ≡ 0.

The first summand vanishes by skewness. For the second use q_k≡N-d mod M and the zero off-diagonal blocks of PP^T. This proves the lemma. For d=2 normalization is always possible in the residue classes used below: make the first row and column +1 by sign changes, choose a second row, and put one of its -1 entries in the second column. A second row all +1 would contradict n_i not≡0 mod M.

## 4. Finite-to-infinite induction

Fix M=128 and odd-length order residue a∈{4,12,...,124}. Choose d,b,P as in section 3 so that T=b(a-d)≡a mod128, T>a and h=(T-a)/128 satisfies 1≤h≤b. Exact ordinary Hadamard matrices at a and a+128 exist (all these orders are at most 252, by the ordinary existence input below).

For j=0,...,h-1, the composition lemma applied to b-j exact matrices at a and j at a+128 gives MH_128(T+128j). For N≥T+128h in the residue, N-T+a=N-128h is at least T and smaller than N. Use one MH_128(N-T+a), provided by induction, and b-1 exact matrices of order a. Their total core size is N. Inductively, all N≥T in the residue are covered. This proof starts at T; it does not assume any of the finite base cases in order to produce large orders.

The following arithmetic ledger specifies every residue. `audit_universal128.py` recomputes the ledger and explicitly builds and checks every P. d=1 uses Paley skew conference matrices, including GF(27). Some d=2 couplings come from symmetric conference matrices tensored with [[0,1],[-1,0]], others from the verified weight-invariant quadruples. See the included `mod256_reduction.py` and `mod128_weighted_core.py` for the explicit recipes.

| a | b | d | T | h (base orders below T) |
|---:|---:|---:|---:|---:|
|4|44|1|132|1|
|12|14|2|140|1|
|20|28|1|532|4|
|28|6|2|156|1|
|36|12|1|420|3|
|44|4|1|172|1|
|52|42|2|2100|16|
|60|54|2|3132|24|
|68|34|2|2244|17|
|76|46|2|3404|26|
|84|26|2|2132|16|
|92|38|2|3420|26|
|100|18|2|1764|13|
|108|30|2|3180|24|
|116|10|2|1140|8|
|124|22|2|2684|20|

The finite base set is the disjoint union of {a,a+128,...,T-128} over these 16 rows. It has 201 elements, maximum 3292. All but 2396,2876,3004 are known ordinary Hadamard orders according to Table 5 of Egan, Kotsireas, London and Ó Catháin, *Recent progress in the construction of Hadamard matrices*, arXiv:2610.27175v2 (3 November 2026), https://arxiv.org/html/2610.27175v2. This is a cited mathematical existence input, not a claim that this package constructs or checks every one of those matrices. An ordinary Hadamard matrix is an MH_128 matrix immediately. The same table guarantees the 32 exact induction seed orders ≤252.

The remaining two explicit witnesses (in addition to 2876) are:

- 2396: L=599, let P be its quadratic character word with P(0)=+1, K the all-ones word except K(0)=-1, J all +1. Quadruple P,K,J,J has every nonzero combined periodic autocorrelation equal to 1792=14*128. Ordinary GS gives the binary matrix.
- 3004: L=751, primitive root 3, assign category 0 to zero, category 1+j to the multiplicative class {3^(10k+j):0≤k<75}. Sign masks (7,113,234,422) have combined periodic autocorrelation 384=3*128 at every nonzero shift. Ordinary GS gives the binary matrix.

`audit_universal128.py` explicitly regenerates these matrices and verifies all 2,869,210 and 4,510,506 distinct pairs respectively, as well as 2876. Thus all 201 finite orders are covered with the cited existence inputs. Section 4 then yields MH_128(4L) for every odd L. For any positive L, write L=2^s u with u odd and tensor MH_128(4u) with the exact Sylvester Hadamard H_(2^s). The tensor Gram is congruent to 4L I modulo128, proving the full assertion, independently of any earlier modulo64 proof.

## 5. Verification and limitations

- `python -m pip install numpy sympy`
- `python verify_2876_mod128.py --save`: standalone explicit order-2876 verification, only NumPy required.
- `python audit_universal128.py`: entire finite ledger, all auxiliary coupling matrices, and all three explicit exceptional witnesses. Prints 11,513,966 exact off-diagonal row-pair checks in total.
- `python gs_multigroup_catalog.py 9`: original search (not necessary for proof). It enumerates sign functions on cyclic product-orbit partitions with at most nine categories, matches modular local correlation/row-sum signatures and uses additive reachability to choose group sizes. The successful signature was found after considering 1718 partitions. The original broad run stopped after finding the decomposition; a focused replay regenerated and verified it. Negative searches are only for the specified restricted architectures.

A formal proof must still translate sections 1, 3 and 4 into Lean, verify the finite witnesses, and explicitly cite or reconstruct the ordinary Hadamard existence results. No Lean certification or peer review is claimed. The new witness is not an ordinary Hadamard matrix and is not a 256-modular matrix. The existence of MH_128 at all multiples of four does imply MH_256 at orders divisible by eight by tensoring with H2, but the odd-length modulo256 cases remain a separate problem.

Reference: Egan et al., cited above, section 5.4 Problem 10 identifies the 128-modular conjecture as open as of that survey. We do not claim first discovery or that Eliahou was unaware of the multigroup construction; a literature and priority audit is still needed.
