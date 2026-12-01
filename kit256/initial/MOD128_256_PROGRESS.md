# Modular Hadamard research: tighter finite reduction and singular-corner construction

Status: no new square witness for 2876. Universal modulo 128 and 256 remain unresolved. No external solution to an outstanding order was imported. Ordinary Hadamard and skew conference existence data are used explicitly as literature inputs, not independently formalized. The new proofs below are informal, not Lean-verified.

## 1. Full exclusion of the four-singleton, twelve nonsingular-corner architecture

Let A=H2=[[1,1],[1,-1]], J=diag(A,...,A) with twelve copies. In the earlier square-first construction, the top 24 rows of the weighted auxiliary matrix have first 24 columns Q=P+wJ, where P has zero diagonal 2x2 blocks and arbitrary binary offdiagonal blocks, and w=-53. Let Z be the 24x4 binary border. The required offdiagonal Gram congruence is

    29 PP^T -(PJ+JP^T)+ZZ^T = 0 (offdiagonal, mod128),

because 29w=-1 mod128 and JJ^T=2I. For rows from different core pairs, x=(PP^T)_ij is even with |x|<=20, s=(PJ+JP^T)_ij has |s|<=4, c=(ZZ^T)_ij has |c|<=4. Among these x, only x=0 can have 29x mod128 within [-8,8]. Hence distinct core row-pairs are exactly orthogonal in P, and c=s exactly. For the two rows within one pair, x is even with |x|<=22, s=0. The only possibilities are x=0,c=0 or x=22 epsilon,c=2 epsilon for epsilon in {-1,1}.

Put R=PJ/2. Every off-diagonal 2x2 block of R has one signed unit entry per row (no requirement on columns). Define U and V to be matrices with one column per rank-one row pair: U contains its unit null direction (1,-epsilon)/sqrt(2), V its unit active direction (1,epsilon)/sqrt(2), extended by zeros to length24. Both matrices have orthonormal columns, mutually orthogonal. If r is their column count, then

    RR^T=11(I+VV^T-UU^T),
    ZZ^T=4I+2(VV^T-UU^T)+2(R+R^T),
    tr(R)=0.

For every column u of U, R^T u=0, so U^T ZZ^T U=2I_r. Hence r<=4. Let Pi be the orthogonal projection onto range(Z), h=rank(Z)<=4, and d=tr(Pi(VV^T-UU^T)). Taking traces after projecting gives tr(Pi R)=24-h-d/2, while Frobenius Cauchy-Schwarz gives

    |tr(Pi R)| <= sqrt(h tr(Pi RR^T)) = sqrt(11h(h+d)).

If r<=3, d<=3 and h<=4: left side >=18.5, right side <=sqrt(308)<18.5, a contradiction. If r=4, Z^T U is square and (Z^T U)^T (Z^T U)=2I, so Z has rank4 and Z^T U U^T Z=2I. Thus

    tr(Pi UU^T)=2 tr((Z^T Z)^(-1)) >= 2*4^2/tr(Z^T Z)=1/3,

using tr(Z^T Z)=96 and the arithmetic-harmonic mean inequality. Since V and U have orthogonal ranges, d<=4-2/3=10/3. The left side is now >=55/3, and the right side <=sqrt(968/3)<55/3. Contradiction. This excludes every binary coupling of the stated 28-coordinate architecture, including rank-one blocks. It does not exclude other core dimensions or deleted corner types.

## 2. Singular deleted corners: a new sufficient equation

In exact H_n, partition into A_i, B_i, C_i, D_i with A_i 2x2. Instead of requiring A_i=A, allow A_i to be the all-ones matrix J2. Such a corner exists by normalizing the first row and choosing a second +1 entry of a different row. Define E_i=C_i A/2, F_i=A B_i/2. Then the rows of E_i and columns of F_i are signed unit vectors. Exactly,

    D_iD_i^T=n_i I-2 E_iE_i^T,
    D_iF_i^T=-E_i K_i, K_i=A A_i^T A/2,
    T_i=F_iF_i^T=A(n_i I-A_i A_i^T)A/4.

For nonsingular A_i=A: K_i=A, T_i=(n_i-2)I/2. For singular A_i=J2: K_i=diag(2,0), T_i=diag(n_i/2-2,n_i/2). For singleton coordinates E=F=1, T=1, K=0. Let Q have zero diagonal 2x2 core blocks, all other entries binary. Form H_ii=D_i on core diagonal and H_ij=E_i Q_ij F_j elsewhere. At n_i=60 mod128 and N=2876, sufficient equations are

    Q T Q^T-K Q^T-Q K^T = diag(2 I_(2b), N I_k) mod128.

Here T,K are the block diagonals. This follows by multiplying blocks using the exact identities above. For b=12,k=4, choose four H60, seven H316, one H444. All are exact Paley matrices and n_i=60 mod128. The resulting 28x28 problem now permits column weights 28,30 (singular) as well as 29,29 (nonsingular). The exclusion in section 1 does not cover this enlarged class. Restricted four-group search Q=I4 tensor U+S4 tensor V, with S4 skew conference, was exhausted for all singular corners (log 7) and for two singular pairs per group (log 3, pair incompatibility). The one-singular-pair case (log 1) was interrupted, not certified UNSAT. No witness. This 12-core/four-singleton dimension count is for modulus128, not 256.

## 3. Improved finite reduction (one and two deleted rows)

For M=128 or 256 and odd length residue a=4 mod8, 4<=a<M, choose:

- d=1: b=a/(a-1) mod M, exact skew conference S of order b.
- d=2: b=(a/2)/(a/2-1) mod M/2, exact skew signed-permutation-block P with PP^T=(b-1)I. If C is symmetric conference of order b, P=C tensor [[0,1],[-1,0]] supplies such a P. Paley supplies C if b-1 is a prime power 1 mod4. Other P supplied by explicitly verified weight-invariant words of lengths 9,11,15,17,19,23,27,39. New words at 17 and 39 were found in this round, then checked exactly. Failed bounded searches at 47 and 53 imply no impossibility.

For both d, T=b(a-d)=a mod M. If T>a, every order N>=T in that residue is attainable from the two ordinary matrices H_a,H_(a+M) and the coupling. To prove: let h=(T-a)/M, 1<=h<=b. N=T+jM for 0<=j<h is constructed from j cores of order a+M and b-j of order a. For N>=T+hM, use one modular core of order N-T+a>=T, smaller than N, and b-1 exact cores of order a. Induct. The composition identities work on modular input matrices directly; do not cancel factors of two modulo M. In particular, the cross block calculation uses D B^T=-C A^T and B B^T=(n_i-2)I mod M, not division of a modular congruence. The known skew conference matrices b<=252 and ordinary H_a,H_(a+M)<=508 are literature inputs (Egan et al. arXiv:2610.27175v2, Tables 3-5). For a=4 the d=2 threshold equals a, so it does not produce increasing orders and must not be used for this induction. Use d=1 or the direct families below.

Core-only ledger: M128 201 odd-length base orders, only catalog exceptions 2396,2876,3004; M256 1003 odd-length base orders, largest 45804. Every odd-length order above 45804 is covered modulo256 by the proved induction and cited small seeds/couplings, independently of unresolved base orders.

## 4. Direct Golay-pair lifting families (standard idea, not a novelty claim)

Let two binary polynomials A,B of equal length m have norm N=A A*+B B*, star denotes inversion z->1/z. Replacing with A+z^m B and A-z^m B doubles length and doubles norm. Put the two words on disjoint intervals of length m followed by a singleton and use a 4x4 Hadamard transform across four disjoint support rows. This produces a binary quadruple of length 2m+1 with norm 4(N+1). Aperiodic divisibility implies periodic divisibility.

For r=1 start with A=B=1+...+z^(n-1), then k-3 doublings for modulus 2^k. This covers L=(M/4)n+1. (At n=0 the pair is empty and the singleton works.) For r=5 use the known pair of length 8n+2, with first n four-blocks A=[1,1,1,1], B=[1,1,-1,-1], center A=[1,-1], B=[1,1], and last n four-blocks A=[1,-1,-1,1], B=[1,-1,1,-1]. Write F=sum_{j=0}^{n-1}z^(4j). Its exact norm is 16 F F*+4: expanding with x=z^(4n), the cross terms cancel using F*=x^(-1)z^4 F (the n=0 case is immediate). After k-6 doublings and the disjoint-support embedding, this covers L=(M/4)n+1+M/16. Thus orders a=4 and a=4+M/4 are covered directly. Removing those residues leaves 197 odd-length base orders at M128 and 976 at M256. The pair route with m=359 cannot solve L=719: for a binary pair of odd length m, the two odd row sums have squares summing to 2 mod8, whereas 2m=6 mod8. Thus a pair with nonzero autocorrelations all divisible by 8 is impossible at this length. This only rules out that specific pair embedding.

## 5. Explicit mod256 witness audit

Of the 976 odd-length base cases, 826 are covered by ordinary-Hadamard catalog or standard existence constructions (the latter using Table 3 and Table 4 ingredient lists and Paley/Cooper-Wallis/Paley-Miyamoto criteria beyond 10000). This is not a new audit of all catalog matrices. Of the remaining 150, 23 are covered by our explicit character witnesses, leaving 127 (23 <=10000, 104 >10000). We verified 24 character witnesses overall (4676 lies in a direct family, so does not count towards the 23). Four full matrices at 2396,4676,7924,9716 were independently checked by exact row-pair popcounts. The other 20 have exact cyclic autocorrelation checks; Goethals-Seidel gives the binary square matrices. No claim that all 24 are new in the literature. Remaining even-length coverage follows by doubling the mod128 result except at 5752, which must still be resolved if 2876 is unresolved. The entire ledger is conservative, not a list of globally open orders.

## 6. Replay

Python 3, NumPy, SymPy, C++17. From this directory:

    python mod256_final_audit.py
    g++ -O3 -std=c++17 -march=native verify_packed.cpp -o verify_packed_native
    python mod256_witnesses.py
    g++ -O3 -std=c++17 singular_corner28.cpp -o singular_corner28
    ./singular_corner28 7
    ./singular_corner28 3

The final audit checks exact auxiliary matrices, all ledger congruences, sample direct-family autocorrelations (general formula proved above), and all 24 witness autocorrelations. It does not constitute a machine-checked proof of the general theorems. The full row-pair replay is limited to four orders. The search code and logs document bounded negative experiments; a killed union search and incomplete singular-corner run are not impossibility proofs.

Reference: Egan, Kotsireas, London, Ó Catháin, *Recent progress in the construction of Hadamard matrices*, arXiv:2610.27175v2 (3 Nov 2026), https://arxiv.org/html/2610.27175v2. Novelty against Eliahou and the wider literature remains unverified. The main potentially distinctive new result is the full rank/spectral obstruction and singular-corner extension, not the standard Golay lift or Paley conference identity.
