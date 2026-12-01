import Hadamard128.Multigroup

/-!
# Lemma A: multigroup Goethals–Seidel theorem (assembled)

Premises, all mod `M`, with `L = Σ m_a`, `r_{a,i} = Σ_x w_{a,i}(x)`,
`C_a(t) = Σ_i Σ_x w_{a,i}(x) w_{a,i}(x+t)`:
1. `C_a(t) ≡ 4 m_a - 4L` for every `a` and `t ≠ 0` in `ZMod m_a`;
2. `r_{a,i} - r_{b,i}` is independent of `i` for `a ≠ b`;
3. `Σ_i (r_{a,i} + r_{b,i}) + 4(L - m_a - m_b) ≡ 0` for `a ≠ b`.
Conclusion: the GS array of `A_1..A_4, R` is an `MH_M(4L)`.
-/

open Matrix

namespace Hadamard128

lemma modM_one (M : ℕ) {ι : Type*} [DecidableEq ι] : modM M (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

section
variable {α β : Type*} [CommRing α] [CommRing β] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma gsArray_map (f : α →+* β) (a b c d R : Matrix ι ι α) :
    (gsArray a b c d R).map f = gsArray (a.map f) (b.map f) (c.map f) (d.map f) (R.map f) := by
  have hb : ∀ p q, (gsBlocks a b c d R p q).map f
      = gsBlocks (a.map f) (b.map f) (c.map f) (d.map f) (R.map f) p q := by
    intro p q
    unfold gsBlocks
    split_ifs <;> simp [Matrix.map_mul, Matrix.map_neg, Matrix.transpose_map]
  ext ⟨p, x⟩ ⟨q, y⟩
  simp only [gsArray, map_apply]
  rw [← hb]; rfl
end

lemma gsArray_modM (M : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c d R : Matrix ι ι ℤ) :
    modM M (gsArray a b c d R)
      = gsArray (modM M a) (modM M b) (modM M c) (modM M d) (modM M R) :=
  gsArray_map _ a b c d R

section
variable {g : ℕ} {m : Fin g → ℕ} [∀ a, NeZero (m a)]

lemma autocorr_shift {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (x y : ZMod n) :
    ∑ z, f (z - x) * f (z - y) = ∑ u, f u * f (u + (x - y)) := by
  symm
  exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun u => by
    simp only [Equiv.coe_addRight, add_sub_cancel_right]; congr 2; ring)

theorem multigroup_isMH (M : ℕ) (w : ∀ a, Fin 4 → ZMod (m a) → ℤ)
    (hw : ∀ a i t, w a i t = 1 ∨ w a i t = -1)
    (P1 : ∀ a (t : ZMod (m a)), t ≠ 0 →
      ((∑ i, ∑ x, w a i x * w a i (x + t) : ℤ) : ZMod M)
        = 4 * (m a : ZMod M) - 4 * ((∑ c, m c : ℕ) : ZMod M))
    (P2 : ∀ a b, a ≠ b → ∀ i j,
      (((∑ t, w a i t) - ∑ t, w b i t : ℤ) : ZMod M) = (((∑ t, w a j t) - ∑ t, w b j t : ℤ) : ZMod M))
    (P3 : ∀ a b, a ≠ b →
      ((∑ i, ((∑ t, w a i t) + ∑ t, w b i t) : ℤ) : ZMod M)
        + 4 * (((∑ c, m c : ℕ) : ZMod M) - m a - m b) = 0) :
    IsMH M (gsArray (genA w 0) (genA w 1) (genA w 2) (genA w 3) Rmat) := by
  have hvec : ∀ i f a t, vec w i f a t = 1 ∨ vec w i f a t = -1 := by
    intro i f a t; cases f
    · exact hw a i (-t)
    · exact hw a i t
  have hA : ∀ i, IsPM (genA w i) := fun i => mg_pm _ (hvec i false)
  have hAt : ∀ i, IsPM (genA w i)ᵀ := fun i => by rw [genA_transpose]; exact mg_pm _ (hvec i true)
  refine ⟨?_, ?_⟩
  · have hb : ∀ p q, IsPM (gsBlocks (genA w 0) (genA w 1) (genA w 2) (genA w 3) Rmat p q) := by
      intro p q
      unfold gsBlocks
      split_ifs <;>
        first
        | exact hA _
        | exact pm_neg (pm_mul_Rmat (hA _))
        | exact pm_mul_Rmat (hA _)
        | exact pm_neg (pm_mul_Rmat (hAt _))
        | exact pm_mul_Rmat (hAt _)
    rintro ⟨p, x⟩ ⟨q, y⟩
    exact hb p q x y
  · have hcard : Fintype.card (Fin 4 × Σ a, ZMod (m a)) = 4 * ∑ c, m c := by
      simp [Fintype.card_sigma, ZMod.card]
    rw [gsArray_modM, hcard]
    have key : ∀ i j f f', modM M (mg (vec w i f)) * modM M (mg (vec w j f'))
        = modM M (mg (vec w j f')) * modM M (mg (vec w i f)) := by
      intro i j f f'
      apply mg_comm_mod
      intro a b hab
      rw [sum_vec, sum_vec, sum_vec, sum_vec]
      exact P2 a b hab i j
    have hT : ∀ i, (modM M (genA w i))ᵀ = modM M (mg (vec w i true)) := by
      intro i; rw [← modM_transpose, genA_transpose]
    refine gs_gram _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← modM_mul, Rmat_sq, modM_one]
    · rw [← modM_transpose, Rmat_transpose]
    all_goals try (rw [← modM_transpose, ← modM_mul, ← modM_mul, genA, mg_mul_Rmat])
    · intro X hX Y hY
      have form : ∀ Z, (Z = modM M (genA w 0) ∨ Z = modM M (genA w 1) ∨ Z = modM M (genA w 2) ∨
          Z = modM M (genA w 3) ∨ Z = (modM M (genA w 0))ᵀ ∨ Z = (modM M (genA w 1))ᵀ ∨
          Z = (modM M (genA w 2))ᵀ ∨ Z = (modM M (genA w 3))ᵀ) →
          ∃ i f, Z = modM M (mg (vec w i f)) := by
        intro Z hZ
        rcases hZ with h | h | h | h | h | h | h | h
        exacts [⟨0, false, h⟩, ⟨1, false, h⟩, ⟨2, false, h⟩, ⟨3, false, h⟩,
          ⟨0, true, h.trans (hT 0)⟩, ⟨1, true, h.trans (hT 1)⟩, ⟨2, true, h.trans (hT 2)⟩,
          ⟨3, true, h.trans (hT 3)⟩]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
      obtain ⟨i, f, rfl⟩ := form X hX
      obtain ⟨j, f', rfl⟩ := form Y hY
      exact key i j f f'
    · -- the Gram sum
      have hsum : modM M (genA w 0) * (modM M (genA w 0))ᵀ + modM M (genA w 1) * (modM M (genA w 1))ᵀ
          + modM M (genA w 2) * (modM M (genA w 2))ᵀ + modM M (genA w 3) * (modM M (genA w 3))ᵀ
          = modM M (∑ i : Fin 4, genA w i * (genA w i)ᵀ) := by
        simp only [Fin.sum_univ_four, ← modM_transpose, ← modM_mul]
        ext i j
        simp [modM, Matrix.add_apply]
      rw [hsum]
      ext ⟨a, x⟩ ⟨b, y⟩
      simp only [modM, map_apply, Int.coe_castRingHom, Matrix.sum_apply, gram_entry]
      by_cases hab : a = b
      · subst hab
        simp only [blockDiagonal'_apply_eq, circ_prod_apply, autocorr_shift]
        by_cases hxy : x = y
        · subst hxy
          have hsq : ∀ i, ∑ u, w a i u * w a i (u + (x - x)) = m a := by
            intro i
            simp only [sub_self, add_zero]
            rw [Finset.sum_congr rfl (fun u _ => sq_of_pm (hw a i u))]
            simp [ZMod.card]
          simp only [hsq, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
          push_cast
          simp only [Fin.sum_univ_four]
          ring
        · have hne : (⟨a, x⟩ : Σ a, ZMod (m a)) ≠ ⟨a, y⟩ := by
            intro h; exact hxy (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          have h1 := P1 a (x - y) (sub_ne_zero.mpr hxy)
          simp only [Matrix.smul_apply, one_apply_ne hne, smul_zero]
          push_cast at h1 ⊢
          simp only [Fin.sum_univ_four] at h1 ⊢
          linear_combination h1
      · have hne : (⟨a, x⟩ : Σ a, ZMod (m a)) ≠ ⟨b, y⟩ := by
          intro h; exact hab (congrArg Sigma.fst h)
        have h3 := P3 a b hab
        simp only [blockDiagonal'_apply_ne _ _ _ hab, Matrix.smul_apply, one_apply_ne hne, smul_zero,
          zero_add]
        push_cast at h3 ⊢
        simp only [Fin.sum_univ_four] at h3 ⊢
        linear_combination h3

/-- **Lemma A**: under premises 1–3 an `MH_M(4L)` exists. -/
theorem multigroup_exists (M : ℕ) (w : ∀ a, Fin 4 → ZMod (m a) → ℤ)
    (hw : ∀ a i t, w a i t = 1 ∨ w a i t = -1)
    (P1 : ∀ a (t : ZMod (m a)), t ≠ 0 →
      ((∑ i, ∑ x, w a i x * w a i (x + t) : ℤ) : ZMod M)
        = 4 * (m a : ZMod M) - 4 * ((∑ c, m c : ℕ) : ZMod M))
    (P2 : ∀ a b, a ≠ b → ∀ i j,
      (((∑ t, w a i t) - ∑ t, w b i t : ℤ) : ZMod M) = (((∑ t, w a j t) - ∑ t, w b j t : ℤ) : ZMod M))
    (P3 : ∀ a b, a ≠ b →
      ((∑ i, ((∑ t, w a i t) + ∑ t, w b i t) : ℤ) : ZMod M)
        + 4 * (((∑ c, m c : ℕ) : ZMod M) - m a - m b) = 0) :
    MHExists M (4 * ∑ c, m c) := by
  have h := mhExists_of_isMH (multigroup_isMH M w hw P1 P2 P3)
  simpa [Fintype.card_sigma, ZMod.card] using h

end

end Hadamard128
