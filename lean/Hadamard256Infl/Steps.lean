import Hadamard256Infl.CPatchDict
import Hadamard256Infl.RankFour

/-!
# Structural step lemmas (for chains and modular seeds)

`cpatch_isMH`, `rank4_isMH`: the specific inflated matrix is `MH_256` (same proofs as
`cpatch_step`, `rank4_step`, which only return existence).  `gs4_isMH`: the GS array of four
group-developed words whose combined autocorrelation is `≡ 0` off zero is `MH_256`.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- Structural form of `cpatch_step`: the inflated matrix itself is `MH_256`. -/
theorem cpatch_isMH {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (A : Matrix τ τ ℤ) (k : τ → τ → G → ℤ) (s : ℕ)
    (hk : ∀ i j z, k i j z = 1 ∨ k i j z = -1)
    (hloc : ∀ i j u, ((∑ l, xcorr (k i l) (k j l) u : ℤ) : ZMod 256) =
      ((A * Aᵀ) i j : ZMod 256) - (if i = j then (s : ZMod 256) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 256) else 0))
    (L : τ → τ → ℤ) (hL : ∀ i j, ∑ z, k i j z - A i j = 128 * L i j)
    (hLrow : ∀ i, Even (∑ j, L i j))
    (ht : Even (Fintype.card τ)) (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hs : Fintype.card τ + Fintype.card ρ = s)
    (hcard : ((Fintype.card τ * Fintype.card G + Fintype.card ρ : ℕ) : ZMod 256) = (s : ZMod 256))
    (B : Matrix τ ρ ℤ) (C : Matrix ρ τ ℤ) (D : Matrix ρ ρ ℤ)
    (hH : IsMH 256 (fromBlocks A B C D : Matrix (τ ⊕ ρ) (τ ⊕ ρ) ℤ)) :
    IsMH 256 (inflate (cpatch k) B C D) := by
  have hsN : ((Fintype.card τ + Fintype.card ρ : ℕ) : ZMod 256) = (s : ZMod 256) := by rw [hs]
  apply isMH_inflate A B C D (cpatch k) hH (fun a b => hk _ _ _)
  · rw [hsN, ← modM_transpose, ← modM_mul, ← modM_transpose, ← modM_mul]
    refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    rw [Matrix.add_apply, mul_repT_apply, rep_mul_apply]
    simp only [modM, map_apply, Int.coe_castRingHom, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    rw [cpatch_gram_apply, hloc i j (x - y)]
    by_cases hij : i = j
    · subst hij
      by_cases hxy : x = y
      · subst hxy; simp
      · have : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, this]
    · simp [hij]
  · -- K R - R A = 128 L', rows of L' have even sums
    have hX : modM 256 (cpatch k) * rep (ZMod 256) τ G - rep (ZMod 256) τ G * modM 256 A =
        modM 256 (cpatch k * rep ℤ τ G - rep ℤ τ G * A) := by
      rw [show modM 256 (cpatch k * rep ℤ τ G - rep ℤ τ G * A) =
          modM 256 (cpatch k * rep ℤ τ G) - modM 256 (rep ℤ τ G * A) from
        Matrix.map_sub _ (fun a b => map_sub _ a b) _ _, modM_mul, modM_mul, modM_rep]
    rw [hX]
    apply cross_zero _ (of fun (a : τ × G) j => L a.1 j) C
      (fun i j => hH.pm (Sum.inr i) (Sum.inl j)) 128 (by norm_num)
    · refine Matrix.ext fun ⟨i, x⟩ j => ?_
      rw [Matrix.sub_apply, cpatch_rep_apply, rep_mul_apply, hL]
      simp
    · rintro ⟨i, x⟩; exact hLrow i
  · exact ccT_zero C (fun i j => hH.pm (Sum.inr i) (Sum.inl j)) ht hp
  · rw [hcard, hsN]

theorem rank4_isMH (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corrW w u : ℤ) : ZMod 256) = if u = 0 then 4 else 4 - (s : ZMod 256))
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((4 * Fintype.card G + (s - 4) : ℕ) : ZMod 256) = ((4 + (s - 4) : ℕ) : ZMod 256))
    (hs : 4 ≤ s)
    (B : Matrix (Fin 4) (Fin (s - 4)) ℤ) (C : Matrix (Fin (s - 4)) (Fin 4) ℤ) (D : Matrix (Fin (s - 4)) (Fin (s - 4)) ℤ)
    (hH : IsMH 256 (fromBlocks cornerA4 B C D : Matrix (Fin 4 ⊕ Fin (s - 4)) (Fin 4 ⊕ Fin (s - 4)) ℤ)) :
    IsMH 256 (inflate (patch4 w) B C D) := by
  have hsN : ((Fintype.card (Fin 4) + Fintype.card (Fin (s - 4)) : ℕ) : ZMod 256) = (s : ZMod 256) := by
    simp only [Fintype.card_fin]; congr 1; omega
  apply isMH_inflate cornerA4 B C D (patch4 w) hH (patch4_pm w hw)
  · -- condition 1
    rw [hsN, modM_patch4]
    refine Matrix.ext fun ⟨p, x⟩ ⟨q, y⟩ => ?_
    rw [gs_gram_gen (circulant fun z => (w 0 z : ZMod 256)) (circulant fun z => (w 1 z : ZMod 256))
      (circulant fun z => (w 2 z : ZMod 256)) (circulant fun z => (w 3 z : ZMod 256))
      (rev (ZMod 256) G) _ rev_mul_rev rev_transpose (circ_mul_rev _) (circ_mul_rev _)
      (circ_mul_rev _) (circ_mul_rev _) (circ_set_comm _ _ _ _) rfl]
    have hA : modM 256 cornerA4 * (modM 256 cornerA4)ᵀ = (4 : ZMod 256) • 1 := by
      rw [← modM_transpose, ← modM_mul]; decide
    simp only [Matrix.add_apply]
    rw [rep_mid_apply, hA]
    simp only [circ_mul_circT_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul]
    have hc := hcorr (x - y)
    simp only [corrW, xcorr, Fin.sum_univ_four] at hc
    push_cast at hc
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true, true_and, xcorr]
      rw [hc]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, this]
    · simp [hpq]
  · -- condition 2: K R = R cornerA4 mod 256
    have : modM 256 (patch4 w) * rep (ZMod 256) (Fin 4) G = rep (ZMod 256) (Fin 4) G * modM 256 cornerA4 := by
      refine Matrix.ext fun ⟨p, x⟩ q => ?_
      rw [mul_rep_apply, rep_mul_apply]
      simp only [modM, map_apply, Int.coe_castRingHom]
      rw [← Int.cast_sum, rowsum_patch4]
      have h1 := hsum (widx p q)
      push_cast at h1 ⊢
      rw [h1, mul_one]
    rw [this, sub_self, Matrix.zero_mul]
  · exact ccT_zero C (fun i j => hH.pm (Sum.inr i) (Sum.inl j)) (by decide) hp
  · simpa [Fintype.card_fin] using hcard

theorem gs4_isMH (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1)
    (hcorr : ∀ u : G, u ≠ 0 → ((corrW w u : ℤ) : ZMod 256) = 0) : IsMH 256 (patch4 w) := by
  have hcorr0 : (corrW w 0 : ℤ) = 4 * Fintype.card G := by
    simp only [corrW, xcorr, zero_add]
    have : ∀ k z, w k z * w k z = 1 := by
      intro k z; rcases hw k z with h | h <;> simp [h]
    simp [this]
  refine ⟨patch4_pm w hw, ?_⟩
  rw [modM_patch4]
  refine Matrix.ext fun ⟨p, x⟩ ⟨q, y⟩ => ?_
  rw [gs_gram_gen (circulant fun z => (w 0 z : ZMod 256)) (circulant fun z => (w 1 z : ZMod 256))
    (circulant fun z => (w 2 z : ZMod 256)) (circulant fun z => (w 3 z : ZMod 256))
    (rev (ZMod 256) G) _ rev_mul_rev rev_transpose (circ_mul_rev _) (circ_mul_rev _)
    (circ_mul_rev _) (circ_mul_rev _) (circ_set_comm _ _ _ _) rfl]
  simp only [Matrix.add_apply, circ_mul_circT_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  by_cases hpq : p = q
  · subst hpq
    by_cases hxy : x = y
    · subst hxy
      have := congrArg (fun z : ℤ => (z : ZMod 256)) hcorr0
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      push_cast at this
      simp only [xcorr, sub_self, true_and, if_true]; rw [this]; push_cast; ring
    · have := hcorr (x - y) (sub_ne_zero.mpr hxy)
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      push_cast at this
      simp only [xcorr, true_and, hxy, if_true, if_false, mul_zero]; rw [this]
  · simp [hpq]

end Hadamard256
