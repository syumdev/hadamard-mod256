import Hadamard256Infl.Bordered

/-!
# Bordered GS, exact version

`Hadamard256Infl.Bordered.bordered_isMH` (Track L3) proves the four-row bordered GS array is
`MH_256` under congruence hypotheses.  This is the same block computation over `ℤ` with exact
hypotheses (combined autocorrelation `-4` at every nonzero shift, word sums `(2,0,0,0)`), giving
an exact Hadamard matrix of order `4(m+1)`.  Used for the bordered inputs (math74 `G(B(.,1))`,
orders 716 and 2292) of Miyamoto's construction.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma circ_set_commZ (a b c d : G → ℤ) :
    ∀ X ∈ ({circulant a, circulant b, circulant c, circulant d, (circulant a)ᵀ, (circulant b)ᵀ,
        (circulant c)ᵀ, (circulant d)ᵀ} : Set (Matrix G G ℤ)),
      ∀ Y ∈ ({circulant a, circulant b, circulant c, circulant d, (circulant a)ᵀ, (circulant b)ᵀ,
        (circulant c)ᵀ, (circulant d)ᵀ} : Set (Matrix G G ℤ)), X * Y = Y * X := by
  have hc : ∀ X ∈ ({circulant a, circulant b, circulant c, circulant d, (circulant a)ᵀ,
      (circulant b)ᵀ, (circulant c)ᵀ, (circulant d)ᵀ} : Set (Matrix G G ℤ)),
      ∃ v, X = circulant v := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, rfl⟩ | exact ⟨_, circ_transpose _⟩
  intro X hX Y hY
  obtain ⟨v, rfl⟩ := hc X hX
  obtain ⟨u, rfl⟩ := hc Y hY
  exact circ_comm v u

theorem bordered_exact (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1)
    (hcorr : ∀ u : G, u ≠ 0 → corrW w u = -4)
    (hsum : ∀ k, ∑ z, w k z = if k = 0 then 2 else 0) :
    IsPM (bordered w) ∧
      bordered w * (bordered w)ᵀ = (Fintype.card (Fin 4 ⊕ (Fin 4 × G)) : ℤ) • 1 := by
  have hcorr0 : (corrW w 0 : ℤ) = 4 * Fintype.card G := by
    simp only [corrW, xcorr, zero_add]
    have : ∀ k z, w k z * w k z = 1 := by
      intro k z; rcases hw k z with h | h <;> simp [h]
    simp [this]
  have pK : ∀ i j, K0 i j = 1 ∨ K0 i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [K0]
  have pE : ∀ i j, E4 i j = 1 ∨ E4 i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [E4]
  have pF : ∀ i j, F4 i j = 1 ∨ F4 i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [F4]
  refine ⟨?_, ?_⟩
  · rintro (i | ⟨i, x⟩) (j | ⟨j, y⟩)
    · exact pK i j
    · simp only [bordered, fromBlocks_apply₁₂]; rw [mul_repT_apply]; exact pE i j
    · simp only [bordered, fromBlocks_apply₂₁]; rw [rep_mul_apply]; exact pF i j
    · exact patch4_pm w hw _ _
  have hGU : patch4 w * rep ℤ (Fin 4) G = (2 : ℤ) • rep ℤ (Fin 4) G := by
    refine Matrix.ext fun ⟨p, x⟩ q => ?_
    rw [mul_rep_apply]
    simp only [Matrix.smul_apply, rep, of_apply, smul_eq_mul]
    rw [rowsum_patch4, hsum (widx p q)]
    fin_cases p <;> fin_cases q <;> simp [widx, cornerA4]
  have hGG : ∀ p q x y, (patch4 w * (patch4 w)ᵀ) (p, x) (q, y) =
      if p = q then (if x = y then (4 * Fintype.card G : ℤ) else -4) else 0 := by
    intro p q x y
    rw [patch4, gs_gram_gen (circulant (w 0)) (circulant (w 1)) (circulant (w 2)) (circulant (w 3))
      (rev ℤ G) _ rev_mul_rev rev_transpose (circ_mul_rev _) (circ_mul_rev _)
      (circ_mul_rev _) (circ_mul_rev _) (circ_set_commZ _ _ _ _) rfl]
    split_ifs with hpq hxy
    · subst hxy
      simp only [Matrix.add_apply, circ_mul_circT_apply]
      have := hcorr0
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      simp only [xcorr, sub_self]; rw [this]
    · simp only [Matrix.add_apply, circ_mul_circT_apply]
      have := hcorr (x - y) (sub_ne_zero.mpr hxy)
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      simp only [xcorr]; rw [this]
    · rfl
  have hK0 : K0 * K0ᵀ = (4 : ℤ) • 1 := K0_gram
  have hE4 : E4 * E4ᵀ = (4 : ℤ) • 1 := E4_gram
  have hF4 : F4 * F4ᵀ = (4 : ℤ) • 1 := F4_gram
  have h0 : K0 * F4ᵀ + (2 : ℤ) • E4 = 0 := cross4
  have h0T : F4 * K0ᵀ + (2 : ℤ) • E4ᵀ = 0 := by decide
  have hGUt : (rep ℤ (Fin 4) G)ᵀ * (patch4 w)ᵀ = (2 : ℤ) • (rep ℤ (Fin 4) G)ᵀ := by
    rw [← transpose_mul, hGU, transpose_smul]
  have card : (Fintype.card (Fin 4 ⊕ Fin 4 × G) : ℤ) = 4 + 4 * Fintype.card G := by
    simp [Fintype.card_sum, Fintype.card_prod]
  set R := rep ℤ (Fin 4) G
  rw [card, bordered, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul,
    smul_zero]
  congr 1
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R, repT_rep,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hK0, hE4, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  · rw [transpose_mul, Matrix.mul_assoc E4, hGUt, Matrix.mul_smul,
      ← Matrix.mul_assoc K0, ← Matrix.smul_mul, ← Matrix.add_mul, h0, Matrix.zero_mul]
  · rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc (patch4 w), hGU,
      Matrix.smul_mul, Matrix.mul_assoc R, ← Matrix.mul_smul, ← Matrix.mul_add, h0T, Matrix.mul_zero,
      smul_zero]
  · refine Matrix.ext fun ⟨p, x⟩ ⟨q, y⟩ => ?_
    rw [Matrix.add_apply, hGG, transpose_mul, Matrix.mul_assoc R, ← Matrix.mul_assoc F4,
      ← Matrix.mul_assoc, rep_mid_apply, hF4]
    simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    · simp [hpq]

end Hadamard256
