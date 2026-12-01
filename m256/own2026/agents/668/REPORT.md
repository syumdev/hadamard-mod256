# n = 668: no 2026-independent MH_256 witness found (obstruction report)

Status: NOT SOLVED. No wit/668.packed or Ind/D668.lean was written. No Lean or mhcheck step was attempted.

## Routes and results (all scripts are in this directory; no external data is read)

1. **Lemma 4 / `cpatch_step`.** The lemma requires Even t, |G| ≡ 1 (mod 128), and an MH_256 seed of order s; any MH seed is accepted, not only a Hadamard one.
   - Decompositions of 668: p=129 with t=4 (s=156) or t=2 (s=412), and p=257 with t=2 (s=156).
   - p=513 (the 9172 route) would need t=1, which is odd and so is excluded by `ht`. p=641 with s=28 also gives t=1.
   - The diagonal target is t − s ≡ 104 (t=4) or 102 (t=2) mod 256.
   - With block sums a ≡ ±1 (mod 128) and |a| ≤ |G|, the natural PAF mean is ≡ −4 (mod ~128). So any patch must have bimodal PAF sums, such as {104, −152} with a 74/54 split at mean −4.
   - That rules out the GS/Williamson-type patches with weight 1. A skew-conference (3,1) patch K = I⊗V + C⊗W, with C the order-4 skew conference matrix, needs WV* self-adjoint and 3P_W + P_V ≡ 104. Counting argument: with symmetric words, 130 free bits face about 320 bits of constraints. Not pursued further.
2. **Plain GS on Z_167 (`checkAbel` / `checkGSN`).** (Z/167)^* = Z_2 × Z_83, so the only nontrivial odd-order subgroup is the squares.
   - `scan_h83.py` is exhaustive over 2^12: the single-word PAFs are {167, −1, 163}, and no sum is ≡ 0.
   - With two free words, two Legendre words need an SDS 2-{167; k1, k2; λ}. The arithmetically possible ones are listed in the log, including the D-optimal case (73, 76, 66). None is known for v = 167, and none is searchable by orbits.
3. **Bordered GS (`checkBord 668 2 83`, the 716 method).** (Z/83)^* has order 82, so the subgroups have order 1, 2, 41 or 82.
   - `bord_orbit.py 82` and `bord_orbit.py 41` are exhaustive: 0 solutions (`bord_small.log`).
   - |H| = 2 gives 84 bits/word against 83 shift classes. That is not exhaustible, and SA had already stalled on it (independent2026).
4. **Multigroup Lemma A (`checkGSN`), several cyclic groups with Σ m_a = 167.** `mg_exh.py` / `mg_exh2.py` run stage 1: for every m < 167 and every multiplier subgroup with ≤ 14 orbits, an exhaustive MITM finds all P1 solutions and their row-sum tuples (`groups_all.jsonl`).
   - 37 sizes have P1 solutions.
   - `mg_match.py` runs stage 2: every 2-, 3-, 4- and 5-group split is checked against P2/P3 mod 256. Result: **0 matches**.
   - Caveat: the stage-1 tuple collection is capped at 2·10^5 key hits × 2000 partners, so tuple sets may be incomplete for the largest spaces.
5. **Conference route (`conf_inflate` / `complex_inflate`).** This needs IsConf 128 of order 78 or 206.
   - Order 78: the off-diagonal |ip| ≤ 76 < 128 forces it to be exact, and 77 is not a sum of two squares, so it is impossible.
   - Order 206: not attempted. It is an open-type exact problem at std ≈ 14.

## Most promising next lever

- Bordered or plain GS with |H| = 2 (symmetric words, 84 bits/word) and a strong local search, or a 4-list MITM on partial orbits.
- A t=4 skew (3,1) patch on Z_129 with multiplier orbits: an unexplored family.

Rebuild: `python3 scan_h83.py; python3 bord_orbit.py 41; python3 mg_exh.py 11; python3 mg_exh2.py 12 14; python3 mg_match.py groups_all.jsonl 2,3,4,5`.

## Follow-up (coordinator levers A and B)

### Lever A: multigroup GS, uncapped

**Lemma (proved here).** In Lemma A with M = 256 and L = 167, a group Z_m with 2 ≤ m ≤ 37 cannot satisfy P1.
- P1 needs autoc ≡ 4m − 156 (mod 256) with |autoc| ≤ 4m.
- For m ≤ 51 the only admissible value is exactly 4m − 156, and it exists only if m ≥ 20.
- Then Σ_{t≠0} autoc = Σr² − 4m forces Σr² = 4m² − 156m + 156, which is negative for 2 ≤ m ≤ 37.

Consequences:
- Two Z_1 groups violate P3, since every pair needs m_a + m_b ≥ 20.
- So every split uses parts in {1} ∪ [38, 166] with at most one part equal to 1. That allows at most 5 groups, and 6-group splits are impossible.
- Unrestricted small groups (m ≤ 16) are therefore excluded by proof rather than by search.
- For 38 ≤ m ≤ 51 the group's PAF must be exactly constant.

**Stage 1, uncapped (`mg_full.py`).** For each orbit choice, it deduplicates words on (PAF mod 256, |r|), then deduplicates pairs on (key, |r_i|, |r_j|), then does a full join. Nothing is truncated.
- Coverage: every m ∈ [38, 166] and every multiplier subgroup with ≤ 14 orbits (`full_c2_11.jsonl`, `full_c12_14.jsonl`).
- The result is the same 133 row-sum tuples over 37 sizes as the capped run. So the earlier caps lost nothing.

**Stage 2 (`mg_match.py full_all1.jsonl 2,3,4,5`).** All 2- to 5-group splits were tried, with exhaustive signs, permutations and offsets. Result: **0 matches**.

This is exhaustive within the orbit restriction (≤ 14 orbits per group). It is not exhaustive for unrestricted words in groups of size m ≥ 38.

### Lever B: unrestricted plain GS on Z_167

The C search is `c/gs167.c`. Moves are single flips with an O(83) incremental update. The cost is Σ (d/4)², where d is the circular distance of the combined PAF to a multiple of 2^k.

- **Progressive 2-adic start at k = 3.** It never cleared level 3 (P ≡ 0 mod 8 at all classes). Mod 2^k the condition is a dense quadratic parity system, and local search does badly on that.
- **Direct k = 8 annealing.** Three runs of 600 s each, about 1.15·10^9 flips per run. The best state still had 41 of 83 classes ≢ 0 (mod 256).
- **Why the relaxation does not help.** The spread of the combined PAF is about 2√167 ≈ 26. So ≡ 0 (mod 256) effectively means = 0. This is the exact GS(668) problem, and 668 is the smallest open Hadamard order.
- **Wagner variant.** Two orbit (Legendre) words plus two free words needs P_A + P_B ≡ const (mod 256). That is an exact SDS 2-{167; k1, k2; λ} (`sds_arith.log`).
- **Why no Wagner list-merge.** (Z/167)^* has no odd-order subgroup that splits the classes into blocks, so there is no block structure to merge over.

### Bottom line

No witness for 668.

Exhaustive negatives:
- Z_167 orbit GS (squares).
- Bordered Z_2 × Z_83 with |H| = 41 and |H| = 82.
- Multigroup with ≤ 14 orbits per group, all splits.
- Groups of size 2–37 in Lemma A (proof).
- Conference seed 78 (proof).
- p = 513 / 641 (t = 1 is odd).

Heuristic negatives:
- Unrestricted Z_167 annealing.

Remaining open levers:
- |H| = 2 (symmetric words) bordered or plain, with a search much stronger than annealing.
- The t = 4 skew (3,1) patch on Z_129.
- An IsConf-128 matrix of order 206.

## Follow-up 2 (2026-11-28): inflation at p = 129 / 257 and the split 167 = 39 + 128

Still NOT SOLVED. No witness, no Lean file.

**Rank-t inflation (Prop. rank / Cor. binary) at p = 129, G = Z_129** (`p129/orbsearch.py`).
- Decompositions: t = 4 with s = 156 (target 104), and t = 2 with s = 412 (target 102).
- Word sums are restricted to |r| ∈ {1, 127, 129}, with an even number of near-constant words.
- Searched every multiplier subgroup of (Z/129)^* with at most 24 orbits: exhaustive for t = 2, and an exhaustive 4-list join for t = 4 wherever the pair count is ≤ 4·10^8.
- Result: **0 solutions.** The only family skipped for t = 4 was |H| = 7 (21 orbits, 2.9·10^5 words).

**Rank-2 inflation at p = 257** (`p129/z257.py`).
- Words are constant on the cyclotomic classes of index e ∈ {2, 4, 8, 16}, with target 102.
- Result: **0 solutions.**

**Why it fails (spectral form).**
- Write the combined PAF as τ + 256e(u). Then S(χ) = Σ|ŵ_i(χ)|² = 4m − τ + 256·ê(χ) must be ≥ 0 for every χ ≠ 1.
- For balanced words the defect set is large (|E| = 52 or 54 at Z_129), and annealing over e never got min S above about −900 (`p129/efeas.py`, `esa.py`).
- The MILP (`p129/milp.py`) hit its time limit, so this is heuristic evidence, not a proof.

**Multigroup split 167 = 39 + 128** (Z_39: an exact GS(156) quadruple; order-128 block: combined PAF ≡ 100 mod 256).
- `split39/rsets.py` derives the allowed order-128 row-sum tuples and defect totals E from P2 and P3. The possible values are E = −51 (small sums), or E even in [2, 24] (sums around 60).
- **Z_2^7 is impossible (proof).**
  1. ê is integer-valued, so S ≥ 0 forces ê ≥ −1.
  2. Hence f = δ_0 + e is positive definite with values in {0, ±1}.
  3. Such an f is a character on a subgroup N, so E ∈ {−1} ∪ {2^k − 1}.
  4. None of these is an allowed E.
- The orbit searches over GF(128) and GF(8)×GF(16) models (`split39/g128.py`, 10 automorphism subgroups) found 0, consistent with the proof.
- **Z_128 (cyclic), MILP (`split39/specmilp.py`):**
  - Infeasible (optimum or dual bound below 0): E = 2, 4, 6, 10, 12, 14.
  - Undecided at the time limit: E = −51, 8, 16, 18. E = 20, 22 and 24 were not run.
  - The earlier ≤ 14-orbit cyclic search for Z_128 found no P1 solutions at all.

**Assessment.**
- In every group-developed family tried, the combined PAF has spread ≈ 2√(n/4) ≈ 26 ≪ 256.
- Wherever the target residue is far from the natural mean, the required defect sets fail, or appear to fail, the spectral test.
- So at n = 668 the mod-256 relaxation buys essentially nothing over exact orthogonality. A 2026-independent MH_256(668) appears to need either a new exact Hadamard matrix of order 668, or a construction whose large inner products are forced by structure. No such construction is known; MH_128(668) was open in the literature before August 2026, as Problem 10 of [EKLO].
