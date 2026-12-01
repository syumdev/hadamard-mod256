import Two.GS
import Hadamard256Infl.Bordered
import L4.Sound

/-!
# Two-sided GS patches over finite abelian groups

* `patch4_transpose`: `(patch4 w)ᵀ = patch4 (wT w)` exactly over `ℤ`, where
  `wT w = (w₀ ∘ neg, -w₁, -w₂, -w₃)` (from `gsArray_transpose` and `circ_transpose`).
  `wT` preserves `±1`, the combined autocorrelation (`corrW_wT`) and maps word sums
  `(s₀, s₁, s₂, s₃)` to `(s₀, -s₁, -s₂, -s₃)` (`sum_wT`).
* `borderedG`: the four-row bordered array with general `4 × 4` border blocks `K E F`;
  `borderedG_isMH` is `bordered_isMH` with the border identities as hypotheses.
  `(bordered w)ᵀ = borderedG K0 F4ᵀ E4ᵀ (wT w)` and the transposed border identities hold
  (`decide`), so `bordered_isMH2`.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Words of the transposed patch. -/
def wT (w : Fin 4 → G → ℤ) : Fin 4 → G → ℤ :=
  fun k z => if k = 0 then w 0 (-z) else -w k z

lemma circ_neg' (v : G → ℤ) : circulant (fun z => -v z) = -circulant v := by
  ext x y; simp [circulant_apply]

theorem patch4_transpose (w : Fin 4 → G → ℤ) : (patch4 w)ᵀ = patch4 (wT w) := by
  rw [patch4, gsArray_transpose _ _ _ _ _ rev_mul_rev rev_transpose (circ_mul_rev _)
    (circ_mul_rev _) (circ_mul_rev _), patch4, circ_transpose]
  have h0 : (fun z => w 0 (-z)) = wT w 0 := by funext z; simp [wT]
  have hk : ∀ k : Fin 4, k ≠ 0 → -circulant (w k) = circulant (wT w k) := by
    intro k hk; rw [← circ_neg']; congr 1; funext z; simp [wT, hk]
  rw [h0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide)]

lemma wT_pm (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) :
    ∀ k z, wT w k z = 1 ∨ wT w k z = -1 := by
  intro k z; unfold wT; split_ifs
  · exact hw _ _
  · exact pm_neg (hw _ _)

lemma corrW_wT (w : Fin 4 → G → ℤ) (u : G) : corrW (wT w) u = corrW w u := by
  simp only [corrW, Fin.sum_univ_four, xcorr, wT, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    neg_mul_neg]
  congr 3
  exact Fintype.sum_equiv (Equiv.subLeft (-u)) _ _ (fun z => by
    simp only [Equiv.subLeft_apply]; rw [mul_comm]; congr 2 <;> abel)

lemma sum_wT (w : Fin 4 → G → ℤ) (k : Fin 4) :
    ∑ z, wT w k z = if k = 0 then ∑ z, w 0 z else -∑ z, w k z := by
  unfold wT
  by_cases hk : k = 0
  · subst hk; simp only [if_true]
    exact Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)
  · simp [hk, Finset.sum_neg_distrib]

/-- The plain GS patch with vanishing combined autocorrelation (mod 256) is two-sided. -/
theorem patch4_isMH2 (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1)
    (hcorr : ∀ u : G, u ≠ 0 → ((corrW w u : ℤ) : ZMod 256) = 0) : IsMH2 256 (patch4 w) := by
  refine ⟨L4.patch4_isMH w hw hcorr, ?_⟩
  rw [patch4_transpose]
  exact L4.patch4_isMH (wT w) (wT_pm w hw) (fun u hu => by rw [corrW_wT]; exact hcorr u hu)

/-! ### Bordered arrays with general border -/

/-- Bordered array with border blocks `K E F`. -/
def borderedG (K E F : Matrix (Fin 4) (Fin 4) ℤ) (w : Fin 4 → G → ℤ) :
    Matrix (Fin 4 ⊕ (Fin 4 × G)) (Fin 4 ⊕ (Fin 4 × G)) ℤ :=
  fromBlocks K (E * (rep ℤ (Fin 4) G)ᵀ) (rep ℤ (Fin 4) G * F) (patch4 w)

lemma bordered_eq (w : Fin 4 → G → ℤ) : bordered w = borderedG K0 E4 F4 w := rfl

theorem borderedG_isMH (K E F : Matrix (Fin 4) (Fin 4) ℤ)
    (pK : ∀ i j, K i j = 1 ∨ K i j = -1) (pE : ∀ i j, E i j = 1 ∨ E i j = -1)
    (pF : ∀ i j, F i j = 1 ∨ F i j = -1)
    (hK0 : modM 256 K * (modM 256 K)ᵀ = (4 : ZMod 256) • 1)
    (hE4 : modM 256 E * (modM 256 E)ᵀ = (4 : ZMod 256) • 1)
    (hF4 : modM 256 F * (modM 256 F)ᵀ = (4 : ZMod 256) • 1)
    (h0 : modM 256 K * (modM 256 F)ᵀ + (2 : ZMod 256) • modM 256 E = 0)
    (h0T : modM 256 F * (modM 256 K)ᵀ + (2 : ZMod 256) • (modM 256 E)ᵀ = 0)
    (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1)
    (hcorr : ∀ u : G, u ≠ 0 → ((corrW w u : ℤ) : ZMod 256) = -4)
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = if k = 0 then 2 else 0) :
    IsMH 256 (borderedG K E F w) := by
  have hcorr0 : (corrW w 0 : ℤ) = 4 * Fintype.card G := by
    simp only [corrW, xcorr, zero_add]
    have : ∀ k z, w k z * w k z = 1 := by
      intro k z; rcases hw k z with h | h <;> simp [h]
    simp [this]
  refine ⟨?_, ?_⟩
  · rintro (i | ⟨i, x⟩) (j | ⟨j, y⟩)
    · exact pK i j
    · simp only [borderedG, fromBlocks_apply₁₂]; rw [mul_repT_apply]; exact pE i j
    · simp only [borderedG, fromBlocks_apply₂₁]; rw [rep_mul_apply]; exact pF i j
    · exact patch4_pm w hw _ _
  have hGU : modM 256 (patch4 w) * rep (ZMod 256) (Fin 4) G = (2 : ZMod 256) • rep (ZMod 256) (Fin 4) G := by
    refine Matrix.ext fun ⟨p, x⟩ q => ?_
    rw [mul_rep_apply]
    simp only [modM, map_apply, Int.coe_castRingHom, Matrix.smul_apply, rep, of_apply, smul_eq_mul]
    rw [← Int.cast_sum, rowsum_patch4]
    push_cast
    have h := hsum (widx p q)
    push_cast at h
    rw [h]
    fin_cases p <;> fin_cases q <;> simp [widx, cornerA4]
  have hGG : ∀ p q x y, (modM 256 (patch4 w) * (modM 256 (patch4 w))ᵀ) (p, x) (q, y) =
      if p = q then (if x = y then (4 * Fintype.card G : ZMod 256) else -4) else 0 := by
    intro p q x y
    rw [modM_patch4, gs_gram_gen (circulant fun z => (w 0 z : ZMod 256)) (circulant fun z => (w 1 z : ZMod 256))
      (circulant fun z => (w 2 z : ZMod 256)) (circulant fun z => (w 3 z : ZMod 256))
      (rev (ZMod 256) G) _ rev_mul_rev rev_transpose (circ_mul_rev _) (circ_mul_rev _)
      (circ_mul_rev _) (circ_mul_rev _) (circ_set_comm _ _ _ _) rfl]
    split_ifs with hpq hxy
    · subst hxy
      simp only [Matrix.add_apply, circ_mul_circT_apply]
      have := congrArg (fun z : ℤ => (z : ZMod 256)) hcorr0
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      push_cast at this
      simp only [xcorr, sub_self]; rw [this]
    · simp only [Matrix.add_apply, circ_mul_circT_apply]
      have := hcorr (x - y) (sub_ne_zero.mpr hxy)
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      push_cast at this
      simp only [xcorr]; rw [this]
    · rfl
  have hGUt : (rep (ZMod 256) (Fin 4) G)ᵀ * (modM 256 (patch4 w))ᵀ =
      (2 : ZMod 256) • (rep (ZMod 256) (Fin 4) G)ᵀ := by
    rw [← transpose_mul, hGU, transpose_smul]
  have card : (Fintype.card (Fin 4 ⊕ Fin 4 × G) : ZMod 256) = 4 + 4 * Fintype.card G := by
    simp [Fintype.card_sum, Fintype.card_prod]
  set R := rep (ZMod 256) (Fin 4) G
  show modM 256 (borderedG K E F w) * (modM 256 (borderedG K E F w))ᵀ = _
  rw [card, borderedG, modM_fromBlocks, modM_mul, modM_mul, modM_transpose, modM_rep,
    fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, smul_zero]
  congr 1
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R, repT_rep,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hK0, hE4, smul_smul, ← add_smul]
    congr 1; ring
  · rw [transpose_mul, Matrix.mul_assoc (modM 256 E), hGUt, Matrix.mul_smul,
      ← Matrix.mul_assoc (modM 256 K), ← Matrix.smul_mul, ← Matrix.add_mul, h0, Matrix.zero_mul]
  · rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc (modM 256 (patch4 w)), hGU,
      Matrix.smul_mul, Matrix.mul_assoc R, ← Matrix.mul_smul, ← Matrix.mul_add, h0T, Matrix.mul_zero,
      smul_zero]
  · refine Matrix.ext fun ⟨p, x⟩ ⟨q, y⟩ => ?_
    rw [Matrix.add_apply, hGG, transpose_mul, Matrix.mul_assoc R, ← Matrix.mul_assoc (modM 256 F),
      ← Matrix.mul_assoc, rep_mid_apply, hF4]
    simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    · simp [hpq]

lemma bordered_transpose (w : Fin 4 → G → ℤ) :
    (bordered w)ᵀ = borderedG K0 F4ᵀ E4ᵀ (wT w) := by
  rw [bordered, borderedG, fromBlocks_transpose, transpose_mul, transpose_mul, transpose_transpose,
    patch4_transpose]
  congr 1
  decide

/-- **Bordered GS, two-sided.** -/
theorem bordered_isMH2 (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1)
    (hcorr : ∀ u : G, u ≠ 0 → ((corrW w u : ℤ) : ZMod 256) = -4)
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = if k = 0 then 2 else 0) :
    IsMH2 256 (bordered w) := by
  refine ⟨bordered_isMH w hw hcorr hsum, ?_⟩
  rw [bordered_transpose]
  refine borderedG_isMH _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (wT w) (wT_pm w hw)
    (fun u hu => by rw [corrW_wT]; exact hcorr u hu) (fun k => ?_)
  · intro i j; fin_cases i <;> fin_cases j <;> simp [K0]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [F4]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [E4]
  all_goals try (rw [← modM_transpose, ← modM_mul]; decide)
  all_goals try (rw [← modM_transpose, ← modM_mul, ← modM_transpose]; decide)
  · rw [sum_wT]
    have := hsum k
    by_cases hk : k = 0
    · subst hk; simpa using this
    · simp only [hk, if_false] at this ⊢; push_cast at this ⊢; rw [this]; simp

end Hadamard256
