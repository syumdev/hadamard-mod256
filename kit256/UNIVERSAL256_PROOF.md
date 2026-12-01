# A constructive computer-assisted proof of the 256-modular Hadamard theorem

**26 November 2026 — consolidated research draft.**

## Abstract

For every positive integer $L$, we construct a binary matrix of order $4L$ whose row Gram matrix is congruent to $4L I$ modulo 256. The proof reduces the 32 possible odd-length order residues to 1,003 finite base orders by a one- and two-coordinate core composition lemma. The finite ledger consists of 852 ordinary-Hadamard existence inputs, 24 initial modular certificates, and 127 later modular certificates. The latter use group-developed arrays, additive multigroup composition, rank-adaptive inflation, weighted conference and fourth-root realizations, and lexicographic character patches. Sylvester tensor multiplication covers the remaining even-length orders. The argument is independent of the proposed universal modulus-128 theorem. The finite certificates and executable integer checks are supplied separately; the ordinary existence results are cited rather than reconstructed. The draft is not Lean-certified or peer-reviewed, and historical priority is not asserted.

## 1. Main theorem and conventions

For a positive integer $M$, write $\operatorname{MH}_M(n)$ for the assertion that there is an $n\times n$ matrix $H$ with entries in $\{-1,1\}$ such that

$$HH^{\mathsf T}\equiv nI_n\pmod M.$$

Congruence means entrywise divisibility over the integers. We use $J_{u,v}$ for the $u\times v$ all-ones matrix and $J_u=J_{u,u}$. No inversion of a nonunit modulo 256 is used. The definition requires the row Gram; column checks are useful additional checks of the supplied constructions, not an inferred consequence of inversion modulo 256.

**Theorem 1 (universal M256, computer-assisted).** For every $L\ge1$, $\operatorname{MH}_{256}(4L)$ holds.

The finite computations and classical existence facts in Sections 4–6 are part of the proof. This is an existence theorem at modulus 256, not an exact Hadamard theorem or an assertion at arbitrary moduli.

## 2. Core composition

**Lemma 2 (skew signed-permutation core composition).** Let $M$ be even, $d\in\{1,2\}$, and $b\ge2$. Let $H_i$ be witnesses to $\operatorname{MH}_M(n_i)$ for $i=1,\ldots,b$, with a common normalized upper-left corner $A=H_d$ (take $H_1=[1]$ and $H_2=\begin{pmatrix}1&1\\1&-1\end{pmatrix}$). Put $q_i=n_i-d$ and $N=\sum_iq_i$. Suppose $n_i\equiv N\pmod M$ for every $i$. Suppose there exists a $bd\times bd$ matrix $P$, partitioned into $d\times d$ blocks, with the following properties:

1. $P_{ii}=0$, and $P_{ij}$ is a signed permutation matrix for $i\ne j$.
2. $P^{\mathsf T}=-P$.
3. $PP^{\mathsf T}=(b-1)I_{bd}$ exactly.

Then $\operatorname{MH}_M(N)$ holds.

*Proof.* Partition

$$H_i=\begin{pmatrix}A&B_i\\C_i&D_i\end{pmatrix},\qquad E_i=C_iA/d.$$

For $d=1$ each row of $E_i$ is a sign. For $d=2$, multiplying a binary row by $A/2$ produces a signed coordinate vector, so $E_i$ is integral. Since $AA^{\mathsf T}=dI_d$ and $A$ is symmetric, $C_i=E_iA$ exactly. The row-Gram hypothesis gives

$$\begin{aligned}
D_iD_i^{\mathsf T}&\equiv n_iI_{q_i}-dE_iE_i^{\mathsf T},\\
D_iB_i^{\mathsf T}&\equiv-dE_i,\\
B_iB_i^{\mathsf T}&\equiv q_iI_d.
\end{aligned}$$

Define $H$ by $H_{ii}=D_i$ and $H_{ij}=E_iP_{ij}B_j$ for $i\ne j$. Each off-diagonal row is a signed row of $B_j$, hence $H$ is binary and square of order $N$.

For diagonal Gram block $i$,

$$\begin{aligned}
(HH^{\mathsf T})_{ii}&\equiv n_iI_{q_i}+\left(-d+\sum_{k\ne i}q_k\right)E_iE_i^{\mathsf T}\\
&=n_iI_{q_i}+(N-n_i)E_iE_i^{\mathsf T}\\
&\equiv NI_{q_i}.
\end{aligned}$$

For distinct $i,j$,

$$ (HH^{\mathsf T})_{ij}\equiv E_i\left[-d(P_{ij}+P_{ji}^{\mathsf T})+\sum_{k\ne i,j}q_kP_{ik}P_{jk}^{\mathsf T}\right]E_j^{\mathsf T}.$$

The first term vanishes by skewness. Because each $q_k\equiv N-d$, the sum is congruent to $(N-d)(PP^{\mathsf T})_{ij}=0$; terms $k=i,j$ already vanish. Thus $HH^{\mathsf T}\equiv NI$. QED.

**Normalization.** When $n_i\not\equiv0\pmod M$, a binary modular witness of order at least two has a normalized $H_2$ corner. Normalize its first row and column to $+1$ by sign changes. The second row cannot be all $+1$, because its inner product with the first would be $n_i\not\equiv0$. Move one negative entry into column two. The top-left corner is now $H_2$. This uses only modular row orthogonality, so the lemma may be iterated on modular output matrices.

## 3. General finite-to-infinite induction

**Lemma 3 (residue-class induction).** Fix a residue $a\in\{4,12,\ldots,252\}$ and choose $b,d,P$ as in Lemma 2. Set

$$T=b(a-d),\qquad h=(T-a)/256.$$

If $h$ is a positive integer and $\operatorname{MH}_{256}(a+256j)$ holds for $0\le j<h$, then $\operatorname{MH}_{256}(n)$ holds for every positive $n\equiv a\pmod{256}$.

*Proof.* Write $n=a+256j$ and use strong induction on $j$. The cases $j<h$ are the assumed finite bases. If $j\ge h$, put $n'=a+256(j-h)=n-(T-a)$. Then $0<n'<n$ and $n'\equiv n\equiv a\pmod{256}$. By induction a witness of order $n'$ exists. Take that witness and $b-1$ copies of a fixed witness of order $a$. Normalize their deleted corners if necessary. The sum of core orders is

$$ (n'-d)+(b-1)(a-d)=n'+T-a=n.$$

Every input order has residue $n$ modulo 256; Lemma 2 applies. QED.

This is a particularly simple induction: only a single fixed seed of order $a$ is required, in addition to the already covered smaller residue-class orders. It does not require the universal M128 theorem, a special starting interval above $T$, or exact orthogonality of the inductively produced matrices.

## 4. The finite arithmetic ledger

For $d=1$, the required congruence is solved by

$$b_1\equiv a(a-1)^{-1}\pmod{256},\quad 0<b_1<256.$$

For $d=2$, choose

$$b_2\equiv (a/2)(a/2-1)^{-1}\pmod{128},\quad 0<b_2<128.$$

The inverses exist because their denominators are odd. We select the smaller positive increasing threshold for which the auxiliary coupling is available. The resulting ledger is:

| $a$ | $b$ | $d$ | $T$ | $h$ |
|---:|---:|---:|---:|---:|
| 4 | 172 | 1 | 516 | 2 |
| 12 | 78 | 2 | 780 | 3 |
| 20 | 28 | 1 | 532 | 2 |
| 28 | 20 | 1 | 540 | 2 |
| 36 | 114 | 2 | 3876 | 15 |
| 44 | 62 | 2 | 2604 | 10 |
| 52 | 42 | 2 | 2100 | 8 |
| 60 | 54 | 2 | 3132 | 12 |
| 68 | 98 | 2 | 6468 | 25 |
| 76 | 46 | 2 | 3404 | 13 |
| 84 | 26 | 2 | 2132 | 8 |
| 92 | 38 | 2 | 3420 | 13 |
| 100 | 76 | 1 | 7524 | 29 |
| 108 | 30 | 2 | 3180 | 12 |
| 116 | 10 | 2 | 1140 | 4 |
| 124 | 22 | 2 | 2684 | 10 |
| 132 | 44 | 1 | 5764 | 22 |
| 140 | 14 | 2 | 1932 | 7 |
| 148 | 122 | 2 | 17812 | 69 |
| 156 | 6 | 2 | 924 | 3 |
| 164 | 12 | 1 | 1956 | 7 |
| 172 | 4 | 1 | 684 | 2 |
| 180 | 124 | 1 | 22196 | 86 |
| 188 | 116 | 1 | 21692 | 84 |
| 196 | 34 | 2 | 6596 | 25 |
| 204 | 110 | 2 | 22220 | 86 |
| 212 | 90 | 2 | 18900 | 73 |
| 220 | 84 | 1 | 18396 | 71 |
| 228 | 18 | 2 | 4068 | 15 |
| 236 | 196 | 1 | 46060 | 179 |
| 244 | 60 | 1 | 14580 | 56 |
| 252 | 52 | 1 | 13052 | 50 |

For $d=1$, take a skew conference matrix of order $b$, obtained as $P=H_b-I_b$ from a skew ordinary Hadamard matrix $H_b$. The needed orders are $4,12,20,28,44,52,60,76,84,116,124,172,196$, all below 356, within the skew-Hadamard existence range in Egan et al. [1, Table 3]. Where $b-1$ is prime the supplied audit directly constructs the quadratic-character conference. For $d=2$, the exact matrices are supplied by `initial/mod256_reduction.py` and `initial/mod128_weighted_core.py`: either a symmetric conference tensored with $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ or an explicitly checked signed-permutation coupling made from four weight-invariant words. In the latter case the script first constructs the weighted Goethals–Seidel array, changes basis in each coordinate pair, and obtains the integer coupling. The audit directly checks each $P$ against the three hypotheses of Lemma 2, including skewness, exact Gram and every block support; therefore no existence conjecture about these couplings is required.

Let

$$\mathcal B=\bigcup_{a=4,12,\ldots,252}\{a+256j:0\le j<h_a\}.$$

The residue classes are disjoint. The table gives $|\mathcal B|=\sum h_a=1003$ and $\max\mathcal B=45804$. These are exact arithmetic statements, replayed by `audit_ledger.py`.

## 5. Finite certificate lemmas

We now explain the constructions used to establish the nonclassical base cases. Their concrete parameters are stored in the supplied certificate files. All identities are over integers (or Gaussian integers in the complex case); the congruences are entrywise.

### 5.1. Group-developed and multigroup Goethals–Seidel arrays

Let $m_1+\cdots+m_k=L$. On each finite abelian group $G_a$ of size $m_a$ take four binary words $w_{a,i}$, with sums $r_{a,i}$ and combined periodic autocorrelation

$$C_a(u)=\sum_{i=1}^4\sum_{x\in G_a}w_{a,i}(x)w_{a,i}(x+u).$$

Form four $L\times L$ binary matrices $A_i$ with diagonal blocks $w_{a,i}(y-x)$ and all other blocks equal to all-ones matrices. Suppose modulo 256:

$$\begin{aligned}
C_a(u)&\equiv4(m_a-L)\quad(u\ne0),\\
r_{a,i}-r_{b,i}&\text{ is independent of }i\quad(a\ne b),\\
\sum_i(r_{a,i}+r_{b,i})+4(L-m_a-m_b)&\equiv0\quad(a\ne b).
\end{aligned}$$

Then the $A_i$ commute pairwise and with their transposes modulo 256. For the cross-block commutator the scalar difference is $(r_{a,i}-r_{b,i})-(r_{a,j}-r_{b,j})$; the other contributions cancel. Within blocks, convolution on an abelian group commutes. The same row-sum formula applies after transposition. The diagonal-block Gram condition is exactly the first congruence; the off-diagonal-block Gram condition is exactly the third. Hence $\sum_iA_iA_i^{\mathsf T}\equiv4LI_L$.

Let $R$ be blockwise inversion $x\mapsto-x$. Then $R^2=I$, $R=R^{\mathsf T}$ and $RA_iR=A_i^{\mathsf T}$. With $A,B,C,D=A_1,A_2,A_3,A_4$, set

$$H=\begin{pmatrix}
A&-BR&-CR&-DR\\
BR&A&-D^{\mathsf T}R&C^{\mathsf T}R\\
CR&D^{\mathsf T}R&A&-B^{\mathsf T}R\\
DR&-C^{\mathsf T}R&B^{\mathsf T}R&A
\end{pmatrix}.$$

Its four diagonal Gram blocks are congruent to $4LI$. The six upper cross Gram blocks (in order 12,13,14,23,24,34) are

$$\begin{aligned}
&(AB-BA)R+CD-DC,\\
&(AC-CA)R+DB-BD,\\
&(AD-DA)R+BC-CB,\\
&(AD^{\mathsf T}-D^{\mathsf T}A)R+BC^{\mathsf T}-C^{\mathsf T}B,\\
&(C^{\mathsf T}A-AC^{\mathsf T})R+BD^{\mathsf T}-D^{\mathsf T}B,\\
&(AB^{\mathsf T}-B^{\mathsf T}A)R+CD^{\mathsf T}-D^{\mathsf T}C.
\end{aligned}$$

All vanish modulo 256. This proves $\operatorname{MH}_{256}(4L)$. For one group, only the combined zero-autocorrelation condition remains. It covers ordinary character masks, higher-index and product-character masks, and the quaternion product certificates, which are verified by regenerating all four binary words and testing their full scalar cyclic autocorrelation. No unproved quaternion cancellation claim is needed.

### 5.2. Four-row bordered construction

Suppose four binary words of length $m$ have combined nonzero-shift autocorrelations $-4$ modulo 256 and row sums $(2,0,0,0)$ modulo 256. Their ordinary GS array $G$ has

$$GG^{\mathsf T}\equiv4(m+1)I-4(I_4\otimes J_m),\qquad GU\equiv2U,$$

where $U=I_4\otimes\mathbf1_m$. Let $F$ be the standard Sylvester matrix of order four, $K_0=2I_4-J_4$, and $E=-K_0F^{\mathsf T}/2$. Direct integer multiplication shows that $E,F,K_0$ are binary Hadamard matrices. The array

$$\begin{pmatrix}K_0&EU^{\mathsf T}\\ UF&G\end{pmatrix}$$

has Gram $4(m+1)I$ modulo 256: the top-left block is $4I+4mI$, the lower-right is $4UU^{\mathsf T}+GG^{\mathsf T}$, and the cross block is $(K_0F^{\mathsf T}+2E)U^{\mathsf T}=0$. This is the construction used for 8396 and 19148.

### 5.3. General inflation (arbitrary seed corner)

**Lemma 4.** Let a seed matrix $H=\begin{pmatrix}A&B\\ C&D\end{pmatrix}$ of order $s$ satisfy $HH^*\equiv\lambda I_s\pmod m$, where $*$ is transpose or conjugate transpose. The corner $A$ is $t\times t$. For an integer $p>0$, let $R=I_t\otimes\mathbf1_p$, and choose a patch $K$ of order $tp$. Set $s'=s+t(p-1)$ and

$$H'=\begin{pmatrix}K&RB\\CR^{\mathsf T}&D\end{pmatrix}.$$

Assume that this assembly has the required entry alphabet, and that the following hold modulo $m$:

$$\begin{aligned}
KK^*&\equiv\lambda I_{tp}+R(AA^*-\lambda I_t)R^{\mathsf T},\\
(KR-RA)C^*&\equiv0,\\
(p-1)CC^*&\equiv0.
\end{aligned}$$

Then $H'H'^*\equiv\lambda I_{s'}$.

*Proof.* Since $AA^*+BB^*\equiv\lambda I$, the upper-left Gram block is $KK^*+RBB^*R^{\mathsf T}\equiv\lambda I$. Since $AC^*+BD^*\equiv0$, the cross Gram is $(KR-RA)C^*\equiv0$. The lower Gram is $pCC^*+DD^*\equiv\lambda I+(p-1)CC^*\equiv\lambda I$. QED.

For binary inflation at modulus 256, take $\lambda=s$, even $s,t$ and $p\equiv1\pmod{128}$; then $s'\equiv s\pmod{256}$ and the third equation follows because every entry of $CC^{\mathsf T}$ is even. The cross equation follows if $KR-RA=128RL$ modulo 256 with even row sums of $L$ (or more generally each row of $(KR-RA)/128$ has even coordinate sum), since all entries of $C$ are odd. This covers the original rank-two/four arrays, dyadic rank-eight patches, octonion arrays and the later nonorthogonal sparse corners. In particular, no exact Hadamard corner is necessary in the general lemma.

A useful local verification form arises if $K$ is composed of group-circulant blocks of order $p$ and $p$ is odd. The constant subspace $\operatorname{im}R$ and $\ker R^{\mathsf T}$ split the module over $\mathbb Z/m\mathbb Z$ for $m$ a power of two (since $R^{\mathsf T}R=pI$ and $p$ is a unit). If $KR=RT$ and $K^*R=RT^*$, the desired Gram action on constants is $\lambda I_t+p(AA^*-\lambda I_t)$, and on the other subspace is $\lambda I$. Checking all blockwise shift correlations is an equivalent finite way to check the first equation, without multiplying a huge dense Gram matrix.

For the first 32 rank-two/four certificates the seed is an explicitly parameterized exact Paley matrix. Every exact ordinary Hadamard matrix of order at least four contains a corner equivalent to $H_4$: normalize four selected rows so the first is all plus, and let the other three signs be $(x,y,z)$. Orthogonality forces the number of occurrences of each triple to be $(s+Txyz)/8$, where $T$ is the triple-product sum. At least one parity class has positive frequency. The four patterns in that parity class form an exact order-four Hadamard corner. Rank two follows from any pair of distinct orthogonal rows. Signed permutations of rows and columns can realize the required rank-two/four sign template. Rank-eight corners and repeated corners are checked explicitly by their certificate routines, not assumed to exist generally.

For the rank-eight dyadic case let $H_h$ be the recursively generated skew Hadamard matrix and $S_h=H_h-I_h$. The patch with $t=2h$ is

$$K=\begin{pmatrix}H_h\otimes W&S_h\otimes V+I_h\otimes Z\\ S_h\otimes V-I_h\otimes Z&H_h^{\mathsf T}\otimes W^{\mathsf T}\end{pmatrix},$$

where $V,Z$ are symmetric group-circulants and all generators commute with each other and their transposes. The supports partition the entries, and the mixed Gram blocks vanish by commutation and skewness. Its diagonal Gram operator is $hWW^{\mathsf T}+(h-1)VV^{\mathsf T}+ZZ^{\mathsf T}$. Thus the local check is the weighted correlation sum with weights $(h,h-1,1)$; the constant-direction sign sums and actual seed corner are independently tested. For the octonion case the patch is $K=\sum_i E_i\otimes W_i$ with disjoint signed-permutation supports and $E_iE_j^{\mathsf T}+E_jE_i^{\mathsf T}=0$ for $i\ne j$. Symmetric commuting generators yield $KK^{\mathsf T}=I\otimes\sum_iW_iW_i^{\mathsf T}$. These finite coefficient identities are checked directly, so no historical or unproved algebraic classification is assumed.

### 5.4. Conference and complex realizations

A real symmetric conference matrix $C$ of order $s$ has zero diagonal and binary off-diagonal entries. If $CC^{\mathsf T}\equiv(s-1)I\pmod{128}$, then

$$\begin{pmatrix}C+I&C-I\\C-I&-C-I\end{pmatrix}$$

is binary and has Gram $2\operatorname{diag}(C^2+I,C^2+I)\equiv2sI\pmod{256}$. Apply Lemma 4 to a conference seed with $m=128,\lambda=s-1,t=32,p=65$. The patch retains the zero diagonal, its off-diagonal entries are binary, and the local equations are checked directly, using even row-sum defects on the constant directions. This covers the five conference certificates from Rounds 9 and 10.

For the complex realization, take a fourth-root matrix $U=X+iY$ of order $s$, where each position has exactly one of $X,Y$ equal to $\pm1$ and the other zero. If $UU^*\equiv sI\pmod{128}$, then

$$\begin{pmatrix}X-Y&X+Y\\X+Y&Y-X\end{pmatrix}$$

is binary and has Gram twice the realification of $UU^*$, hence is $\operatorname{MH}_{256}(2s)$. The two Round 11 certificates start from $U=C+iI$ for an exact symmetric conference seed and use Lemma 4 at $m=128,t=16,p=65$ with a Gaussian-integer patch. The code checks phase admissibility, all shift Grams, and constant-direction parity. This supplies orders 4076 and 7148, without an exact target-order existence assumption.

### 5.5. Lexicographic character inflation (the final two modular-seed constructions)

Let $a,b\equiv3\pmod4$ be odd prime powers, $p=ab$, and write $\chi_q$ for the quadratic character of $\mathbb F_q$ with value zero at zero. Define on the additive product $G=\mathbb F_a\times\mathbb F_b$

$$d(x,y)=\begin{cases}\chi_a(x),&x\ne0,\\\chi_b(y),&x=0.\end{cases}$$

The group-developed matrix $D_1$ of $d$ is skew, with zero diagonal, zero row sums and binary off-diagonal entries. Its autocorrelation is $p-1$ at zero, $p-b-1$ at shifts $(0,v)$ with $v\ne0$, and $-b$ at shifts $(u,v)$ with $u\ne0$: expand the correlation using the quadratic-character correlation $-1$ at each nonzero shift and the zero character sums. Therefore

$$D_1D_1^{\mathsf T}=bI+(p-1)(I_a\otimes J_b)-bJ_p.$$

$W=I+D_1$ is binary, has row/column sums one and $WW^{\mathsf T}=I+D_1D_1^{\mathsf T}$. When $p\equiv1\pmod{256}$, its Gram on sum-zero directions is congruent to $(b+1)I$.

Suppose a binary modular seed of order $s$ has corner $A$ matching the signs of a weighing matrix $Q$ at all its nonzero positions, with $QQ^{\mathsf T}=wI_t$. Set

$$K=Q\otimes W+(A-Q)\otimes J_p.$$

The two terms have disjoint supports: on an active block $A=Q$, while an inactive block is constant binary. Thus $K$ is binary. The constant action is $A$ modulo 256 and the complementary Gram is $w(b+1)I$. If $w(b+1)\equiv s\pmod{256}$, Lemma 4 yields $\operatorname{MH}_{256}(s+t(p-1))$.

Two final witnesses use this lemma:

| Target | Modular seed $s$ | $t$ | $(a,b)$ | $p$ | $w(b+1)$ |
|---:|---:|---:|---:|---:|---:|
| 5884 | 764 | 10 | (19,27) | 513 | 252 |
| 7388 | 1244 | 12 | (27,19) | 513 | 220 |

Seed 764 is a GS array on $\mathbb F_{191}$, primitive root 19, index 10, masks $(0,152,222,1718)$. Seed 1244 is a GS array on $\mathbb F_{311}$, primitive root 17, index 10, masks $(200,1982,360,188)$. A mask bit of one denotes a negative sign; the zero category is 0 and nonzero powers are grouped by exponent modulo 10. The exact combined nonzero-shift correlation is 256 in each seed. The weighing matrices are exact conference matrices of orders 10 and 12 respectively. The explicitly saved signed corner embeddings are `r12/mod256_round12/5884.json` and `7388.json`.

The last remaining certificate at order 7628 uses $s=5580,t=16,p=129$ with $G=\mathbb F_3\times\mathbb F_{43}$. Its compatible sparse weighing coefficients $M,N$ satisfy $MM^{\mathsf T}=32I$, $NN^{\mathsf T}=4I$ and $MN^{\mathsf T}=NM^{\mathsf T}$. On the sum-zero subspace the patch acts as $M\otimes I+N\otimes D_1$. Skewness of $D_1$ and amicability cancel the mixed terms. The $128NN^{\mathsf T}$ subgroup defect vanishes modulo 256, leaving $(32+43\cdot4)I=204I\equiv5580I$. The binary realization and the constant-direction parity conditions are explicitly verified in `solve.py`, giving $5580+16\cdot128=7628$. See Round 12's README and `amicable.json` for all entries, not merely these scalar summaries.

## 6. Finite base verification

**Lemma 5 (finite certificate coverage).** Every $n\in\mathcal B$ satisfies $\operatorname{MH}_{256}(n)$.

*Proof (finite exact verification plus cited classical existence).* The exact manifest `base_certificate_index.csv` contains each member of $\mathcal B$ once and gives its construction or external existence input. The partition is as follows:

| Class | Count |
|---|---:|
| Ordinary Hadamard existence, $n\le10000$ | 573 |
| Paley I, $n>10000$ | 82 |
| Paley II, $n>10000$ | 72 |
| Cooper–Wallis/Williamson constructions, $n>10000$ | 67 |
| Paley–Miyamoto block product, $n>10000$ | 58 |
| Initial modular certificates | 24 |
| Later modular certificates | 127 |
| **Total** | **1003** |

The first five rows use the explicit published existence data and construction theorems of [1, Tables 3–5]. For orders at most 10,000 the code checks the complement of the survey's complete exceptional list. For larger orders it checks prime-power parameters and the ingredient conditions for the indicated ordinary construction. The elementary predicate is in `initial/mod256_reduction.py`, `exact_by_standard`. For example, the Cooper–Wallis criterion checks $n=4tw$ with a known $T$-matrix of order $t$ and known Williamson-type matrices of order $w$; $t=1$ is the Williamson-array case. These ordinary matrices have exact Gram $nI$ and hence satisfy the required congruence. This is reliance on published mathematical existence results, not a claim that the package supplies or freshly reconstructs all 852 ordinary matrices.

The initial 24 modular certificates are four quadratic-character quadruples and 20 product-character quadruples, with masks in `initial/mod256_extended_products.json` and a short formula in `initial/mod256_final_audit.py`. All their exact autocorrelation congruences were replayed during consolidation.

The later 127 certificate records are indexed by order in `exception_certificate_index.csv`. The sets are disjoint, and their union is exactly the original working list of 127 exceptions, not merely a count of discoveries. The proof does not use the six temporary literature-only substitutions from Round 4; their corresponding orders all have later independent modular certificates. The allocation is:

| Round | New counted certificates | Construction |
|---:|---:|---|
| 1 | 54 | Multigroup GS |
| 2 | 2 | Bordered GS |
| 3 | 2 | Quaternion product followed by GS |
| 4 | 5 | Higher-index character GS |
| 5 | 9 | Character GS with hierarchical matching |
| 6 | 37 | 32 rank-two/four, 2 dyadic rank-eight, 3 inflation chains |
| 7 | 7 | 3 product-character GS, 4 octonion patches |
| 9 | 4 | Weighted conference inflation |
| 10 | 2 | Conference and arbitrary-corner weighted inflation |
| 11 | 2 | Fourth-root inflation |
| 12 | 3 | Lexicographic and amicable inflation |
| **Total** | **127** | |

Round 8 found no additional complete witness and is not counted. Unverified large-corner candidates and all unsuccessful searches are excluded. The finite certificate lemma is an exact, reproducible computational assertion: the supplied code regenerates the words/patches, checks the hypotheses of Section 5, and in selected cases also reconstructs and checks the entire binary square matrix in both orientations. The master replay and the round README files specify the exact checks. For any fully reconstructed binary matrix, an independent direct Gram check can be made by packing each row and testing $n-2\operatorname{popcount}(x\mathbin{\mathrm{XOR}}y)\equiv0\pmod{256}$ for every pair of distinct packed rows. This uses no floating-point approximation.

The last three full witnesses have the following independently recorded integer check counts (each direction separately):

| Order | Distinct row pairs | Distinct column pairs | Failures |
|---:|---:|---:|---:|
| 5884 | 17,307,786 | 17,307,786 | 0 |
| 7388 | 27,287,578 | 27,287,578 | 0 |
| 7628 | 29,089,378 | 29,089,378 | 0 |

The original discovery and clean-replay logs are in Round 12. All three assemblies were regenerated during this consolidation. The new `audit_ledger.py` independently reconciles their indices with the earlier finite reduction and checks that no member of $\mathcal B$ is left unassigned. It prints:

```
PASS: 32 residue classes, 1003 distinct finite bases, max 45804
PASS: 852 classical + 24 initial modular + 127 later modular = 1003
PASS: later certificate records cover the original 127 exceptions exactly; no literature-only replacement counted
Uncovered base orders: []
```

Applying the constructions and the cited ordinary existence facts to every index establishes the finite certificate lemma. QED.

## 7. Proof of Theorem 1

Fix a positive integer $L$. Write $L=2^ku$ with $u$ odd and $k\ge0$.

First let $n_0=4u$. Then $n_0\equiv4\pmod8$, so its residue modulo 256 is some $a\in\{4,12,\ldots,252\}$. Section 4 supplies the coupling and threshold for this residue. Lemma 5 supplies all $h_a$ finite base orders, and Lemma 3 supplies every subsequent order in the same residue. Thus a binary $H_0$ of order $n_0$ exists with

$$H_0H_0^{\mathsf T}\equiv n_0I_{n_0}\pmod{256}.$$

Let $S_k=H_2^{\otimes k}$, with $S_0=[1]$. Its exact Gram is $2^k I_{2^k}$. Set $H=H_0\otimes S_k$. This matrix is binary, square of order $4u2^k=4L$, and

$$\begin{aligned}
HH^{\mathsf T}&=(H_0H_0^{\mathsf T})\otimes(S_kS_k^{\mathsf T})\\
&\equiv(n_0I_{n_0})\otimes(2^kI_{2^k})\\
&=4L I_{4L}\pmod{256}.
\end{aligned}$$

Therefore $\operatorname{MH}_{256}(4L)$ holds for all positive integers $L$. $\square$

## 8. Reproduction, scope and limitations

The accompanying ZIP contains the original source packages (preserved as research archives), the consolidated ledger program, the complete CSV indexes and fresh replay logs. Extract the outer ZIP, run `python unpack_archives.py`, install NumPy and SymPy, and run `python audit_ledger.py`. Use `python replay_local.py` to replay the finite local certificates; this can generate sizable packed matrices in some rounds. Run with ordinary Python, not `python -O`, because several upstream exact verifiers use assertions. A C++20 compiler is required only for direct full-matrix packed verification; follow the individual README instructions to reproduce those additional checks. The replay program does not rerun any discovery search. In the consolidated package all 127 orders have concrete certificate records, all original 24 local congruences and all 127 later local/corner certificate families were freshly replayed using their existing verification routines. Prior full-matrix logs are retained and are explicitly distinguished from fresh local replays. This is not an independently rewritten implementation of every constructor and checker; a separate adversarial audit is still desirable.

The use of [1] is a substantive classical-existence dependency, including ordinary base orders and some one-coordinate skew couplings. No new published solution to any of the 127 original missing orders is used in this final ledger. The length-59 Turyn ingredient used by the quaternion certificate is classical sequence data and is included and checked. Unlike the earlier working proof, this consolidated version does not use the M128 theorem or the two direct Golay residue families. In exchange, it counts 26 additional ordinary base orders from the same published catalogue and the already verified order 4676 as an initial modular certificate. The total is thus 1,003 instead of the reduced 976. No new unverified mathematical claim is needed for that simplification.

The theorem is a computer-assisted proof draft with explicitly identified external existence inputs. The numerical certificate statements and general algebra should be subjected to independent mathematical and software review before publication. No Lean certification, independent proof of every catalogued ordinary matrix, or claim of first historical discovery is made.

## Reference

[1] R. Egan, I. S. Kotsireas, S. London and P. Ó Catháin, *Recent progress in the construction of Hadamard matrices*, arXiv:2610.27175v2, 3 November 2026, especially Tables 3–5 and the Goethals–Seidel and bordered constructions. https://arxiv.org/html/2610.27175v2 .

This reference supplies earlier ordinary existence facts; the explicit modular certificate ledger is part of the present research package.
