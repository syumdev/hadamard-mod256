# Modulo 256 Hadamard research — 26 November 2026

Status: 54 new explicit witnesses relative to the earlier 127-order unresolved ledger. 73 orders remain. Universal modulo 256 is NOT proved. The existing finite reduction and ordinary Hadamard existence inputs have not been independently audited in this run. The 128-modular theorem is still awaiting its independent universal audit, although its specific 2876 witness was rechecked here.

## Verification

`python -m pip install numpy sympy`

`python verify.py` regenerates every local word from its character/orbit mask, checks all nonzero cyclic shifts and all cross-group equations exactly, and checks the stored row sums and correlation histograms. The proof below converts the witnesses to square binary matrices without an additional search.

`python verify.py --full 6876` additionally constructs the full matrix and checks all row and column pairs by exact Python integer population count. For faster portable replay:

```
g++ -O3 -std=c++20 verify_packed.cpp -o verify_packed
python verify.py --write-packed 6876
./verify_packed 6876 256 6876.packed
./verify_packed 6876 256 6876.columns.packed
```

Repeat for 7572. `replay.log` records completed local checks for all 54 certificates and full row and column C++ checks for both small witnesses. `python verify.py --prior128` reconstructs and checks the earlier 2876 mod128 witness independently. No full Gram replay of the other 52 new mod256 matrices is claimed; their existence follows by the construction theorem, checked via local arithmetic.

## Construction theorem (from prior modulo 128 proof)

Let N=4L, L=sum m_a. Choose four binary words w_ai on the cyclic group of size m_a, with r_ai=sum_x w_ai(x) and combined autocorrelation C_a(t)=sum_i sum_x w_ai(x)w_ai(x+t). Suppose modulo M:

1. C_a(t)=4m_a-N for all nonzero shifts.
2. r_ai-r_bi is independent of i for each a,b.
3. sum_i(r_ai+r_bi)+N-4(m_a+m_b)=0 for distinct a,b.

Let A_i have diagonal blocks circ(w_ai) and all offdiagonal blocks +1, and R be blockwise inversion. A_i commute with each other and their transposes modulo M: diagonal blocks commute, and the difference of offdiagonal product blocks is exactly the row-sum difference in condition 2. Also R A_i R=A_i^T. The sum A_i A_i^T is N I modulo M, by conditions 1 and 3. The classical Goethals-Seidel array, as implemented in build(), then has Gram N I modulo M. This theorem also works on finite abelian local groups using group translations and inversion, though the present certificates use cyclic groups only.

## Equivalent difference-family criterion for at least three groups

Write S_ai={x:w_ai(x)=-1}, k_ai=|S_ai|, D_a(t)=sum_i |S_ai intersect (S_ai+t)|. Then r_ai=m_a-2k_ai and C_a(t)=4m_a-4 sum_i k_ai+4D_a(t). At M=256, the three conditions are equivalent to:

* sum_i k_ai is congruent to L modulo 64, and all groups have the same sum modulo 128;
* D_a(t)=0 modulo 64 for every nonzero t;
* k_ai-k_bi is independent of i modulo 128.

Proof: condition 3 is sum_i k_ai+sum_i k_bi=2L modulo 128. Three or more groups imply all sums equal modulo 128 and twice their common value is 2L modulo 128. Conditions 1 and 2 then give the other two conditions, and the reverse implications are immediate. This is a useful reformulation, not a claim of historical novelty.

## More general constant-subspace gluing

The all-ones coupling may be relaxed. Let H_a be a local GS matrix of size 4m_a whose Gram is N I + (4m_a-N) I_4 tensor J_m_a modulo M. Its restriction to the four block-constant directions is the integer matrix Q_a=Q(r_a), where Q is the quaternion left-multiplication array. For every ordered a != b, choose any binary order-four Hadamard F_ab, and use offdiagonal block F_ab tensor J_(m_a,m_b). The diagonal Gram is N I modulo M automatically. The cross Gram is zero exactly when

Q_a F_ba^T + F_ab Q_b^T + sum_(k != a,b) m_k F_ak F_bk^T = 0 mod M.

This follows from ordinary block multiplication and constant row/column sums. It removes the prior global modular-commutativity constraint, but finding compatible couplings is a separate problem. Bounded experiments for 2876 and 3004 with two or three groups did not find a witness. No impossibility conclusion is claimed.

## Remaining blockers

`remaining_orders.json` contains the 73 still-unresolved orders from the recovered earlier ledger. 21 are below 10000. The smallest is 2876, then 3004. These are unresolved by the present construction, not necessarily open in the literature. The previously reported 45804 large-order threshold depends on earlier exact existence inputs and has not been freshly audited here. Orders divisible by eight follow from the universal mod128 theorem by tensoring with H2, conditional on the universal mod128 proof being validated.

## Reproducible search and limits

New certificates were discovered by enumerating sign masks on multiplicative-orbit partitions, matching pairs of autocorrelation vectors, and solving additive reachability for shared signatures. Direct single-group GS searches were also used. Some large scans were cut off by execution limits; no exhaustive failure claims are made. Historical priority relative to Eliahou or other authors is not established. Existing GS arrays, difference sets, and cyclic character methods are classical.
