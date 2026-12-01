# M256 round 6 — rank-adaptive and dyadic inflation

Status: 37 of the 55 prior outstanding orders have constructive certificates (32 one-step rank-2/4 patches, two rank-8 patches, three chains). 18 remain. No new external existence catalog or ready-made Hadamard matrix was used; exact seeds are constructed from classical quadratic-character formulas, not claimed novel. The older finite reduction and its dependencies are inherited. The UMHT conversation previously reported 2876 and 3004; this package independently reconstructs and fully checks them. No general Lean verification or historical priority claim.

## Inflation theorem for modulus 256

Let H of order s satisfy HH^T = s I mod 256, partition H=[A B; C D], A an exact binary Hadamard corner of even order t. Let p = 1 mod 128, R=I_t tensor 1_p (tp by t), N=s+t(p-1). For a binary K of order tp, sufficient equations are

    KK^T = s I + (t-s) R R^T mod 256
    (KR-RA) C^T = 0 mod 256.

Then X=[K RB; CR^T D] is binary and XX^T = N I mod 256. Proof: R^TR=pI, BB^T=sI-AA^T=(s-t)I. The upper-right block is KR C^T+RB D^T=(KR-RA)C^T by AC^T+BD^T=0. Bottom-right is sI+(p-1)CC^T. All CC^T entries are even (t even); p-1 divisible by128, so this vanishes modulo256. Also N=s mod256. In the uniform-row-sum construction KR=r RA with r=1 or129 mod256, and AC^T has even entries. More generally each row of KR-RA is 128 times an integer vector with even coordinate sum, which suffices since C is binary. All operations are integer and no modular division is used.

## Rank 2 and 4 patches

For p=ab take the additive product of finite fields F_a x F_b. Categories c_q(0)=0, c_q(nonzero square)=1, c_q(nonsquare)=2. Mask m defines w(x,y)=1-2*((m>>(3*c_a(x)+c_b(y)))&1). Circulants on this group commute with each other and their transposes; reversal J0:x->-x intertwines each with its transpose. For rank2 use [[W0,-W1 J0],[W1 J0,W0]], for rank4 use the Goethals-Seidel array in verify.py. Their Gram is I_t tensor sum W_i W_i^T. Require combined nonzero-shift correlation t-s mod256 and common sequence sum r=1 or129 mod256. Then the diagonal is tp=t mod256, as required, and the constant-subspace action is r times the scalar-sign array A. These conditions yield the theorem above. The direct verifier uses all shifts over the actual product group, not the search's class-count formula. F27 uses the irreducible X^3-X+1 over F3, verified by checking its three possible roots. No external word data.

The exact Paley seed constructors use the quadratic-character matrix Q, Q Q^T=qI-J and Q^T=chi(-1)Q. Type I: [[1,1^T],[-1,I+Q]] when q=3 mod4. Type II: symmetric conference F=[[0,1^T],[1,Q]], FF^T=qI when q=1 mod4, then [[F+I,F-I],[F-I,-F-I]]. Primality and parameter arithmetic checked. Any exact H of order at least4 contains an H4-equivalent corner: select four rows, normalize first row to +1 by column signs; pairwise orthogonality of the other three sign coordinates and their balance imply the frequency of a triple (x,y,z) is (s+T xyz)/8, where T is the triple product sum. At least one parity has positive frequency, hence all its four patterns occur and give a Hadamard corner. An H2 corner follows from two orthogonal rows. Thus the large rank2/4 seed corners follow mathematically, without constructing all large matrices. The full replay explicitly finds corners for the selected small seeds.

For 2876 use s=828, q=827, p=513=19*27, t=4, masks 510,58,0,58; exact combined nonzero autocorrelation distribution 968:486,1992:26, both equal -56 mod256. Both rows and columns pass all 4,134,250 pairs.

## Dyadic coefficient construction

Define H_1=[1] and H_(2h)=[[H_h,H_h],[-H_h^T,H_h^T]]. Then H_h H_h^T=hI and H_h+H_h^T=2I (induction); S_h=H_h-I has S_h^T=-S_h and S_h S_h^T=(h-1)I. Let h be an even power of two, t=2h, and W,V,Z binary group circulants on a group of odd order p=1 mod128. Require V,Z symmetric. All W,V,Z and transposes commute. The patch is

    K = [[H_h tensor W,         S_h tensor V + I_h tensor Z],
         [S_h tensor V - I_h tensor Z, H_h^T tensor W^T]].

It is binary since the two coefficient supports in each off-diagonal block partition its entries. The cross Gram block vanishes exactly by commutation of H_h with S_h, W with V and Z. Both diagonal Gram blocks equal

    I_h tensor (h WW^T + (h-1) VV^T + ZZ^T).

Require weighted nonzero-shift correlations t-s mod256. The diagonal equals tp=t mod256. All three word sums are 1 or129 mod256, with V and Z having the same residue. In each row of KR-RA the parity of the number of 128 differences is even: the W part has h entries, the V and Z part together h entries. Therefore the cross condition holds for arbitrary binary C. The exact corner A is H_t; for t>4 its presence in the seed is NOT automatic, and must be certified. For 3004 and 5308 the verifier finds the H8 corner explicitly.

For p=129=3*43, h=4, masks (23,510,0), row sums residues (1,129,129), the weighted correlations equal 8-188 mod256. Seed 1980 (q1979) yields 3004; seed 4284 (q4283) yields 5308. Full row and column checks pass both. The same patch can be iterated: the t rows and columns with equal group coordinate zero in K form an exact corner equivalent to H_t. This is checked directly on the small coefficient matrix, not assumed for arbitrary patches. Chains: 4284 -> 5308 -> 6332; 10428 -> 11452 -> 12476 (the latter intermediate is a different witness to the one-step rank4 certificate); 1980 -> 14268 -> 21436 (two rank4 patches). All chain conditions and initial seed corners explicitly checked; 6332 also full verified.

## Results and limitations

patch_candidates.json contains 32 one-step certificates; dyadic_verified.json contains two more; all_chain_certificates.json contains three. The sets are disjoint; newly_covered_orders.json and remaining_orders.json are the exact ledger difference. Full row and column pair verifications done for 2876, 7916, 8380, 3004, 5308, 6332. Other certificates rely on exact local checks and the proved assembly identities. No full matrix replay claimed for them. dyadic_candidates.json contains seven additional larger-rank candidates whose patch correlations passed but whose large exact seed corners have NOT been established. They are NOT counted. In particular, residue 252 has a rank32 p129 patch, but finding explicit H32-equivalent corners in appropriate small seeds is the next open task. No universal M256 theorem yet. The prime-only high-index and mixed-sum searches did not yield additional counted cases; these bounded experiments do not establish nonexistence.

## Replay (Python 3, NumPy, SymPy, C++20)

    g++ -O3 -std=c++20 -march=native verify_packed.cpp -o verify_packed
    python verify.py 2876 7916 8380
    python dyadic_verify.py
    python verify_chains.py
    for n in 2876 7916 8380 3004 5308 6332; do
      for k in rows columns; do ./verify_packed "$n" 256 "$n.$k.packed"; done
    done

The Python scripts check local arithmetic and generate packed matrices; the C++ verifier uses exact Hamming distances. Packed matrices are omitted from the archive because they can be regenerated. Search replay: python patch_search.py; python closure.py; python dyadic_search.py. The original ledger is included. The old literature-based proof dependencies are not re-audited here.
