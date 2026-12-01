# M256 round 12: closure of the finite exception ledger

Status: all three outstanding orders in Round 11 (5884, 7388, 7628) now have independently constructed full binary witnesses. Exact packed row-pair and column-pair checks pass for all three. This closes the inherited list of 127 finite exceptions. It supplies the missing witnesses for the proposed universal M256 proof, conditional on the validity and completeness of the prior finite-to-infinite reduction, its ordinary existence inputs, and universal M128 (for orders divisible by eight). It is not a fresh independent audit of that infinite proof. No new external target-order solutions were imported. Classical character and GS formulas and earlier independently generated seed words are reused; no historical priority or Lean certification is claimed.

## Reproduce

Python 3, NumPy, SymPy, C++20 compiler. Run `./replay.sh` from this directory. It reconstructs all three binary matrices from compact data, checks local shifts in both directions, and writes packed rows and columns; the independent C++ program checks every unordered pair. `CXXFLAGS` can be set to `-O3 -march=native` on a compatible compiler for speed. The six packed files are intentionally omitted from the ZIP. A clean replay regenerated all three matrices and checked 7628 with the portable compiler flags; the initial combined command hit its time limit thereafter. A separate native-popcount invocation on those regenerated files verified 7388 and 5884 in both orientations. The combined actual output is in `full_verify.log`. The original discovery runs also checked all six orientations successfully.

The compact seed corners are saved in `7628.json`, `7388.json`, and `5884.json`. `solve.py`, `solve7388.py`, and `solve5884.py` replay them with `--replay`; without that flag they rediscover the corner by deterministic-seeded bounded search. `base.py` supplies finite-field character matrices and the Goethals–Seidel array. `amicable.py`, `search12.py`, `seedparts.py`, and `filtered.cpp` are optional discovery programs. The 1244 seed was found by the filtered search in this round; the 764 seed's masks were recovered from Round 3's independent orbit-mask search and checked anew. `seedresults.txt`, `seedlog.txt`, `seeddesc.txt`, and `seedparts.txt` preserve the new seed-search inputs and output. Negative search outcomes are not nonexistence proofs.

## 1. Lexicographic skew character construction

Let a,b be odd prime powers congruent to 3 modulo 4, p=ab, and let chi_a,chi_b be their quadratic characters (zero at zero). Define d(x,y)=chi_a(x) for x nonzero and d(0,y)=chi_b(y). The group circulant D is skew, has zero row sums, and has zero diagonal and binary off-diagonal entries. Its exact autocorrelation is p-1 at zero, p-b-1 at shifts (0,v) with v nonzero, and -b at shifts (u,v) with u nonzero. This follows by expanding the correlation: for u nonzero the two terms containing the inner character sum vanish, leaving b times the outer character correlation -1; for u=0 there are (a-1)b contributions from nonzero outer coordinates and the inner character correlation. Thus

    DD^T = b I + (p-1)(I_a tensor J_b) - b J_p.

The matrix W=I+D is binary, has row and column sums 1, and satisfies WW^T=I+DD^T. If p=1 mod 256, W acts on the sum-zero subspace with Gram multiplier b+1 modulo 256. All character data and local correlations used in the certificates are checked exactly.

## 2. Sparse single-generator inflation

Let H be an MH_256(s) with arbitrary t by t binary corner A. Partition H=[[A,B],[C,D0]]; here D0 is the unexpanded part of H, not the character matrix D above. Set R=I_t tensor 1_p. Suppose Q is a real weighing matrix of order t and weight w, with Q Q^T=wI, and its nonzero signs agree with A. Define

    K = Q tensor W + (A-Q) tensor J_p,
    H' = [[K, RB],[C R^T,D0]].

The supports of Q and A-Q are disjoint; K is binary. Since W has row/column sums 1 and p=1 mod 256, KR=RA mod 256. On the block-constant subspace K acts as A modulo 256, and on the blockwise sum-zero subspace its Gram acts as w(b+1)I. The subspaces form a direct sum over Z/256Z because p is odd. If w(b+1)=s mod 256, then

    KK^T = sI + R(AA^T-sI)R^T (mod 256).

Multiplication of H' by its transpose now yields (s+t(p-1))I mod 256. In the lower-right block use R^TR=pI; in the upper-right block use KR=RA and AC^T+BD0^T=0. This argument only assumes a modular Hadamard seed, not exact orthogonality and not an exact Hadamard corner.

Order 7388: s=1244,t=12,p=513,a=27,b=19,w=11. Q is the skew conference from the quadratic character of F_11, explicitly stored in amicable12.json. The seed is GS over F_311 with primitive root 17, index 10, and masks (200,1982,360,188); its combined nonzero-shift correlations are all 256. The sparse corner is recorded in 7388.json. W has nonzero-shift correlations -19 (494 shifts), 493 (18 shifts); Gram multiplier 20 mod 256. The patch multiplier is 11*20=220=s mod 256. N=1244+12*512=7388.

Order 5884: s=764,t=10,p=513,a=19,b=27,w=9. Q is the symmetric conference from the quadratic character of F_9 (F_3[z]/(z^2-2)); the seed is GS over F_191 with primitive root 19, index 10, and masks (0,152,222,1718); its combined nonzero-shift correlations are all 256. The sparse corner is recorded in 5884.json. W has nonzero-shift correlations -27 (486 shifts), 485 (26 shifts); Gram multiplier 28 mod 256. The patch multiplier is 9*28=252=s mod 256. N=764+10*512=5884.

In both seeds, category 0 denotes zero, and category 1+j is the multiplicative class of powers whose exponent is j modulo 10. Mask bit 1 denotes entry -1. In both patches GF(27) is represented using F_3[z]/(z^3-z+1), with coefficient ordering specified in base.py.

## 3. Amicable weighing-pair inflation at p=129

For 7628 take s=5580,t=16,p=129,a=3,b=43. The exact seed is the Paley-II matrix obtained from F_2789. A0 and B0 in amicable.json are signed weighing matrices of order 8 satisfying

    A0 A0^T=4I, B0 B0^T=7I, A0 B0^T=B0 A0^T.

Define X=[[0,1],[1,0]], J=[[0,1],[-1,0]], and

    M=J tensor A0 + 2 I_2 tensor B0,
    N=X tensor A0.

Their exact identities are MM^T=32I, NN^T=4I, NM^T=MN^T (and corresponding column identities). Hence MM^T+43 NN^T=204I=sI mod 256. The subgroup term 128 NN^T is zero mod 256; this is essential because p-1=128, not 256.

For each position of the corner, construct the local block as follows. On a nonzero N entry, use the word M_ij at zero and N_ij d(x) at nonzero x. On a nonzero M entry outside the support of N, use sign(M_ij) at zero and its negative at nonzero x. Otherwise use the constant word A_ij. Match the nonzero signs of M to the seed corner. All entries are binary. The induced operator on the blockwise sum-zero subspace is M tensor I + N tensor D. Its Gram is sI by the displayed coefficient identities and the vanishing subgroup term. On block-constant vectors K has action T=A+128L; all row and column sums of L are even (verified directly; in this example each row and column has four active N entries and twelve remaining entries). This implies T T^T=AA^T mod 256, since all entries of A are odd. Also KR=RT and R^TR=pI. Because s,t are even, the bottom-right Gram correction 128 CC^T vanishes mod 256, and the cross Gram correction 128 LC^T vanishes since L has even row sums. The target local Gram formula follows on both complementary subspaces, using sI+p(AA^T-sI)=AA^T mod 256. Thus the same inflation yields MH_256(7628). Full local shift Grams and the packed square matrix are checked independently; the proof does not rely solely on the coefficient derivation.

## 4. Results

| order | rows (distinct pairs) | columns (distinct pairs) | failures |
|---:|---:|---:|---:|
| 5884 | 17,307,786 | 17,307,786 | 0 |
| 7388 | 27,287,578 | 27,287,578 | 0 |
| 7628 | 29,089,378 | 29,089,378 | 0 |

Total 147,369,484 unordered pair checks; zero failures. All diagonal Gram entries follow from binary admissibility. All three order dimensions and binary admissibility are checked before packing. The C++ verifier rejects malformed byte lengths and nonzero padding.

## 5. Scope of universal claim

The prior work reduced all odd-generator orders n=4 mod 8 to a finite set, with an eventual construction for larger orders and 127 exceptional orders in the initial working ledger. Earlier rounds supplied certificates for 124 of those exceptions; Round 12 supplies the last three. The ledger is now empty. The full universal theorem additionally requires a consolidated audit of all the earlier witnesses, coverage arithmetic and induction inputs, plus the M128 theorem used in the tensor doubling argument. No new external existence catalogs were used in Round 12, but the earlier work contains classical ordinary-Hadamard existence inputs and some classical sequence data. An empty ledger is not a substitute for auditing those dependencies. The general constructions are not Lean-certified and historical novelty has not been established.
