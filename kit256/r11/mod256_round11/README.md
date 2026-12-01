# M256 round 11: complex sparse-correction inflation

Status: two new explicitly constructed and fully verified binary witnesses, orders 4076 and 7148. Remaining orders in the inherited 127-case finite reduction: 5884, 7388, 7628. This is not a proof of universal M256. No published solutions at the two target orders were imported. Classical quadratic-character identities are used and directly replayed. Earlier induction and finite base dependencies are inherited rather than re-audited here. The construction has not been Lean-formalized or historically novelty-audited.

## Reproduction

Requirements: Python 3, NumPy, SymPy and a C++20 compiler. From this directory:

```
python verify_236.py --write
c++ -O3 -std=c++20 verify_packed.cpp -o verify_packed
for n in 4076 7148; do
  ./verify_packed "$n" 256 "$n.rows.packed"
  ./verify_packed "$n" 256 "$n.columns.packed"
done
```

The Python verifier uses the compact coefficient and seed-corner certificates, checks all local Gram shift matrices in both orientations using integer arithmetic, reconstructs the full matrix, checks that every entry is binary, and produces packed rows and columns. The C++ program independently checks every pair using XOR/popcount. Packed matrices are omitted from the ZIP because they are reproducible. `full_verify.log` records the executed checks. Optional discovery replay: `python verify_236.py --search --write` rediscovers seed embeddings. `c++ -O3 -std=c++17 coefficient_csp.cpp -o coefficient_csp; ./coefficient_csp < coeff_input.txt` replays the coefficient search. The discovery C++ uses GCC's bits/stdc++.h; the verifier uses standard headers. Do not conflate exploratory bounded failures with nonexistence proofs.

## 1. Complex-to-binary realization

Let U=A+iB be a square matrix of order s with fourth-root entries (exactly one of A_ij,B_ij is ±1 and the other is 0). If UU* = sI modulo 128 in Gaussian integers, form

    H = [[A-B,A+B],[A+B,B-A]].

H is binary and its Gram is twice the realification of UU*, i.e. its diagonal blocks are 2 Re(UU*) and its upper/lower off-diagonal blocks are respectively -2 Im(UU*) and +2 Im(UU*). Hence HH^T = 2s I modulo 256.

For seed s=1014 or 2550, set q=s-1, prime and 1 modulo 4. Define symmetric C with C_00=0, C_0x=C_x0=1 for field coordinates x, and C_xy=chi_q(y-x) in the field portion. U=C+iI. The quadratic character has zero sum and correlation -1 at nonzero shifts, so CC^T=(s-1)I and UU*=sI exactly. The code independently checks the character identities.

## 2. Inflation

Select t=16 identical row and column coordinates, using sign conjugation and permutation. Write U=[[A,B],[C,D]], where A is the complex corner and B,C are real binary. Let p=65 and R=I_t tensor 1_p. Replace with U'=[[K,RB],[CR^T,D]]. The desired order is s+t(p-1), congruent to s modulo 128. It suffices that

    KR=RT, T-A=64 L,
    KK*=sI+R(AA*-sI)R^T (mod 128),

where L is Gaussian integral and every row sum of both its real and imaginary parts is even. Indeed top-left Gram equals KK*+RBB*R^T=sI. Cross Gram is R(TC*+BD*)=64 RLC*=0 modulo 128 since C is binary and L has even row sums. Bottom-right Gram is p CC*+DD*=sI+64CC*=sI modulo 128 since t is even and C is real binary. Corresponding column identities are checked independently in the implementation, with even column sums of L. This proves the claim without any requirement that A be orthogonal. The exact local check is stronger than relying only on the coefficient identities on the sum-zero subspace.

## 3. Sparse Gaussian coefficient correction

Use H4=H2 tensor H2, X=[[0,1],[1,0]], Z=diag(1,-1), J=[[0,1],[-1,0]]. The initial Gaussian coefficients are

    P0=(-X tensor I2-Z tensor X) tensor H4,
    P1=(J tensor I2+Z tensor J) tensor H4,
    Z0=(Z tensor Z) tensor I4,
    M0=P0-Z0+iI16,
    N=iP1.

The initial pair satisfies M0 M0*=10I, NN*=8I, M0 N*+N M0*=0. Search for F in positions unused by both M0 and N, with two entries of the form ±1±i per row. Instead of requiring F to anticommute separately with M0, require (M0+F)(M0+F)*=14I and (M0+F)N*+N(M0+F)*=0. Impose symmetric real sign support for the seed. The exact finite candidate search generated 350 possibilities per row including a norm-four single-entry option, then filtered pairwise row compatibility, arc consistency and DFS. The successful correction has two norm-two entries in each row and column. It is stored in coeff_solution.txt (interleaved integer real/imaginary coordinates). The verifier explicitly checks all these identities in both orientations and the sign support.

Let d(x) be chi_5(x mod 5) if x mod 5 is nonzero, and chi_13(x mod 13) otherwise, on Z_65. The symmetric zero-diagonal circulant D has zero row sums and exact Gram

    DD^T=13I+64(I5 tensor J13)-13J65

in CRT ordering. In the subspace orthogonal to block-constant vectors, the replacement acts as M tensor I+N tensor D with M=M0+F. Its modular Gram is (14+8*13)I=118I mod128; the extra 8*64 term vanishes. Every block is realized by fourth-root entries: diagonal blocks have i at zero shift and Z0_ii elsewhere; active P0 blocks have P0_ij at zero and i P1_ij d(x) elsewhere; F blocks have Re(F_ij) at zero and -i Im(F_ij) elsewhere; remaining blocks are constant signs from A. The verifier directly checks phase admissibility, seed sign embedding, constant-direction parity and every local shift Gram for K and K*. The resulting orders are 2*(1014+16*64)=4076 and 2*(2550+16*64)=7148.

## 4. Verified results

4076: 8,304,850 unordered pairs in each direction; 7148: 25,543,378 in each direction. Total 67,696,456 exact pair tests, no failures. Compact embeddings are in certificates_236.json. The remaining three cases are not solved by this module: their required complex Gram residues are 126, 110, 102, rather than 118. Exploratory module, complex circulant, compressed support, Clifford, six-signature and restricted coefficient searches are not proofs of impossibility. Some completed only within finite restricted families or time bounds. Latest parallel UMHT compressed/prime-chain developments were reviewed; their lower-modulus coverage was not assumed to transfer to modulus 256.
