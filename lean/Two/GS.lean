import Two.Basic
import Hadamard128.MultigroupGS
import Hadamard256.GSCheckSound
import Hadamard256Infl.GSGen

/-!
# Two-sided Goethals–Seidel arrays

`gsArray_transpose`: if `Rᵀ = R` and `X R = R Xᵀ` for `X ∈ {a,b,c,d}` (and `R R = 1`), then
`(gsArray a b c d R)ᵀ = gsArray aᵀ (-b) (-c) (-d) R`, again a GS array.  Its hypotheses for
`gs_gram` follow from the original ones (the commuting set is the original set up to signs, and
`aᵀ a = a aᵀ`), so the column Gram is the same block-diagonal matrix (`gs_gram_col`,
`gs_gram_gen_col`).  No cancellation of non-units is used.

Consequences: Lemma A is two-sided (`multigroup_isMH2`, `multigroup_exists2`), and so is the
native GS-word checker (`checkGSN_sound2`).
-/

open Matrix

namespace Hadamard128

section ring
variable {α : Type*} [CommRing α] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma tR_of {R X : Matrix ι ι α} (hRR : R * R = 1) (hX : X * R = R * Xᵀ) : Xᵀ * R = R * X :=
  calc Xᵀ * R = R * (R * Xᵀ) * R := by rw [← Matrix.mul_assoc, hRR, Matrix.one_mul]
    _ = R * (X * R) * R := by rw [hX]
    _ = R * X := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hRR, Matrix.mul_one]

theorem gsBlocks_transpose (a b c d R : Matrix ι ι α) (hRR : R * R = 1) (hRt : Rᵀ = R)
    (hbR : b * R = R * bᵀ) (hcR : c * R = R * cᵀ) (hdR : d * R = R * dᵀ)
    (p q : Fin 4) : (gsBlocks a b c d R q p)ᵀ = gsBlocks aᵀ (-b) (-c) (-d) R p q := by
  have hbR' := tR_of hRR hbR
  have hcR' := tR_of hRR hcR
  have hdR' := tR_of hRR hdR
  fin_cases p <;> fin_cases q <;>
    simp only [gsBlocks, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.zero_eta, Fin.mk_one] <;>
    simp [transpose_mul, transpose_neg, hRt, ← hbR, ← hcR, ← hdR, ← hbR', ← hcR', ← hdR']

theorem gsArray_transpose (a b c d R : Matrix ι ι α) (hRR : R * R = 1) (hRt : Rᵀ = R)
    (hbR : b * R = R * bᵀ) (hcR : c * R = R * cᵀ) (hdR : d * R = R * dᵀ) :
    (gsArray a b c d R)ᵀ = gsArray aᵀ (-b) (-c) (-d) R := by
  ext ⟨p, x⟩ ⟨q, y⟩
  simp only [transpose_apply, gsArray]
  rw [← gsBlocks_transpose a b c d R hRR hRt hbR hcR hdR p q, transpose_apply]

/-- Hypotheses of `gs_gram` transfer to the transposed array. -/
lemma gs_hyps_transpose (a b c d R : Matrix ι ι α) (hRR : R * R = 1)
    (haR : a * R = R * aᵀ) (hbR : b * R = R * bᵀ) (hcR : c * R = R * cᵀ) (hdR : d * R = R * dᵀ)
    (hcomm : ∀ X ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix ι ι α)),
      ∀ Y ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix ι ι α)), X * Y = Y * X) :
    (aᵀ * R = R * aᵀᵀ) ∧ ((-b) * R = R * (-b)ᵀ) ∧ ((-c) * R = R * (-c)ᵀ) ∧ ((-d) * R = R * (-d)ᵀ) ∧
    (∀ X ∈ ({aᵀ, -b, -c, -d, aᵀᵀ, (-b)ᵀ, (-c)ᵀ, (-d)ᵀ} : Set (Matrix ι ι α)),
      ∀ Y ∈ ({aᵀ, -b, -c, -d, aᵀᵀ, (-b)ᵀ, (-c)ᵀ, (-d)ᵀ} : Set (Matrix ι ι α)), X * Y = Y * X) ∧
    (aᵀ * aᵀᵀ = a * aᵀ) := by
  have S : ∀ X ∈ ({aᵀ, -b, -c, -d, aᵀᵀ, (-b)ᵀ, (-c)ᵀ, (-d)ᵀ} : Set (Matrix ι ι α)),
      ∃ X' ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix ι ι α)), X = X' ∨ X = -X' := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, transpose_transpose, transpose_neg] at hX
    rcases hX with h | h | h | h | h | h | h | h <;> rw [h]
    exacts [⟨aᵀ, by simp, Or.inl rfl⟩, ⟨b, by simp, Or.inr rfl⟩, ⟨c, by simp, Or.inr rfl⟩,
      ⟨d, by simp, Or.inr rfl⟩, ⟨a, by simp, Or.inl rfl⟩, ⟨bᵀ, by simp, Or.inr rfl⟩,
      ⟨cᵀ, by simp, Or.inr rfl⟩, ⟨dᵀ, by simp, Or.inr rfl⟩]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [transpose_transpose]; exact tR_of hRR haR
  · rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, hbR]
  · rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, hcR]
  · rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, hdR]
  · intro X hX Y hY
    obtain ⟨X', hX', hX⟩ := S X hX
    obtain ⟨Y', hY', hY⟩ := S Y hY
    have := hcomm X' hX' Y' hY'
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, this]
  · rw [transpose_transpose]; exact hcomm _ (by simp) _ (by simp)

/-- Column Gram of a GS array. -/
theorem gs_gram_col (a b c d R : Matrix ι ι α) (m : α)
    (hRR : R * R = 1) (hRt : Rᵀ = R)
    (haR : a * R = R * aᵀ) (hbR : b * R = R * bᵀ) (hcR : c * R = R * cᵀ) (hdR : d * R = R * dᵀ)
    (hcomm : ∀ X ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix ι ι α)),
      ∀ Y ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix ι ι α)), X * Y = Y * X)
    (hsum : a * aᵀ + b * bᵀ + c * cᵀ + d * dᵀ = m • 1) :
    (gsArray a b c d R)ᵀ * gsArray a b c d R = m • 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gs_hyps_transpose a b c d R hRR haR hbR hcR hdR hcomm
  have e : (gsArray a b c d R)ᵀ * gsArray a b c d R
      = (gsArray a b c d R)ᵀ * ((gsArray a b c d R)ᵀ)ᵀ := by rw [transpose_transpose]
  rw [e, gsArray_transpose a b c d R hRR hRt hbR hcR hdR]
  refine gs_gram _ _ _ _ _ m hRR hRt h1 h2 h3 h4 h5 ?_
  rw [h6]; simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hsum

/-- Column Gram of a GS array, general Gram block. -/
theorem gs_gram_gen_col (a b c d R Sg : Matrix ι ι α)
    (hRR : R * R = 1) (hRt : Rᵀ = R)
    (haR : a * R = R * aᵀ) (hbR : b * R = R * bᵀ) (hcR : c * R = R * cᵀ) (hdR : d * R = R * dᵀ)
    (hcomm : ∀ X ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix ι ι α)),
      ∀ Y ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix ι ι α)), X * Y = Y * X)
    (hsum : a * aᵀ + b * bᵀ + c * cᵀ + d * dᵀ = Sg) :
    ∀ p q x y, ((gsArray a b c d R)ᵀ * gsArray a b c d R) (p, x) (q, y) = if p = q then Sg x y else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gs_hyps_transpose a b c d R hRR haR hbR hcR hdR hcomm
  have e : (gsArray a b c d R)ᵀ * gsArray a b c d R
      = (gsArray a b c d R)ᵀ * ((gsArray a b c d R)ᵀ)ᵀ := by rw [transpose_transpose]
  rw [e, gsArray_transpose a b c d R hRR hRt hbR hcR hdR]
  refine gs_gram_gen _ _ _ _ _ Sg hRR hRt h1 h2 h3 h4 h5 ?_
  rw [h6]; simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hsum

end ring

/-! ### Lemma A, two-sided -/

section
variable {g : ℕ} {m : Fin g → ℕ} [∀ a, NeZero (m a)]

theorem multigroup_isMH_col (M : ℕ) (w : ∀ a, Fin 4 → ZMod (m a) → ℤ)
    (hw : ∀ a i t, w a i t = 1 ∨ w a i t = -1)
    (P1 : ∀ a (t : ZMod (m a)), t ≠ 0 →
      ((∑ i, ∑ x, w a i x * w a i (x + t) : ℤ) : ZMod M)
        = 4 * (m a : ZMod M) - 4 * ((∑ c, m c : ℕ) : ZMod M))
    (P2 : ∀ a b, a ≠ b → ∀ i j,
      (((∑ t, w a i t) - ∑ t, w b i t : ℤ) : ZMod M) = (((∑ t, w a j t) - ∑ t, w b j t : ℤ) : ZMod M))
    (P3 : ∀ a b, a ≠ b →
      ((∑ i, ((∑ t, w a i t) + ∑ t, w b i t) : ℤ) : ZMod M)
        + 4 * (((∑ c, m c : ℕ) : ZMod M) - m a - m b) = 0) :
    IsMH M (gsArray (genA w 0) (genA w 1) (genA w 2) (genA w 3) Rmat)ᵀ := by
  have hrow := multigroup_isMH M w hw P1 P2 P3
  refine ⟨isPM_transpose hrow.pm, ?_⟩
  have hcard : Fintype.card (Fin 4 × Σ a, ZMod (m a)) = 4 * ∑ c, m c := by
    simp [Fintype.card_sigma, ZMod.card]
  rw [modM_transpose, transpose_transpose, gsArray_modM, hcard]
  have key : ∀ i j f f', modM M (mg (vec w i f)) * modM M (mg (vec w j f'))
      = modM M (mg (vec w j f')) * modM M (mg (vec w i f)) := by
    intro i j f f'
    apply mg_comm_mod
    intro a b hab
    rw [sum_vec, sum_vec, sum_vec, sum_vec]
    exact P2 a b hab i j
  have hT : ∀ i, (modM M (genA w i))ᵀ = modM M (mg (vec w i true)) := by
    intro i; rw [← modM_transpose, genA_transpose]
  refine gs_gram_col _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · -- the Gram sum (same computation as in `multigroup_isMH`)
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

/-- **Lemma A, two-sided.** -/
theorem multigroup_exists2 (M : ℕ) (w : ∀ a, Fin 4 → ZMod (m a) → ℤ)
    (hw : ∀ a i t, w a i t = 1 ∨ w a i t = -1)
    (P1 : ∀ a (t : ZMod (m a)), t ≠ 0 →
      ((∑ i, ∑ x, w a i x * w a i (x + t) : ℤ) : ZMod M)
        = 4 * (m a : ZMod M) - 4 * ((∑ c, m c : ℕ) : ZMod M))
    (P2 : ∀ a b, a ≠ b → ∀ i j,
      (((∑ t, w a i t) - ∑ t, w b i t : ℤ) : ZMod M) = (((∑ t, w a j t) - ∑ t, w b j t : ℤ) : ZMod M))
    (P3 : ∀ a b, a ≠ b →
      ((∑ i, ((∑ t, w a i t) + ∑ t, w b i t) : ℤ) : ZMod M)
        + 4 * (((∑ c, m c : ℕ) : ZMod M) - m a - m b) = 0) :
    MH2Exists M (4 * ∑ c, m c) := by
  have h := mh2Exists_of_isMH2 ⟨multigroup_isMH M w hw P1 P2 P3, multigroup_isMH_col M w hw P1 P2 P3⟩
  simpa [Fintype.card_sigma, ZMod.card] using h

end

end Hadamard128

namespace Hadamard256

open GSCheck Hadamard128 Finset

/-- **Soundness of the GS-word checker, two-sided.** Same proof as `checkGSN_sound`, ending in
`multigroup_exists2`. -/
theorem checkGSN_sound2 (M n : ℕ) (W : Groups) (h : checkGSN M n W = true) : MH2Exists M n := by
  simp only [checkGSN, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hS, h1⟩, h2⟩, h3⟩, hn⟩ := h
  rw [okShape, allTo_iff] at hS
  rw [okP1, allTo_iff] at h1
  rw [okP2, allTo_iff] at h2
  rw [okP3, allTo_iff] at h3
  set g := W.size
  let m : Fin g → ℕ := fun a => gsz W a.val
  have : ∀ a, NeZero (m a) := fun a => by
    have := hS a.val a.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨Nat.pos_iff_ne_zero.mp this.1⟩
  let w : ∀ a, Fin 4 → ZMod (m a) → ℤ := fun a i x => wd W a.val i.val x.val
  have hL : (∑ c, m c : ℕ) = total W := by
    rw [total, natSumTo_eq]; exact Fin.sum_univ_eq_sum_range (fun c => gsz W c) g
  have hrs : ∀ a i, (∑ t, w a i t) = rsum W a.val i.val := by
    intro a i; rw [rsum, sumTo_eq]; exact sum_zmod_val (fun x => wd W a.val i.val x)
  have hsum4 : ∀ F : ℕ → ℤ, (∑ i : Fin 4, F i.val) = ∑ i ∈ range 4, F i :=
    fun F => Fin.sum_univ_eq_sum_range F 4
  have key := multigroup_exists2 M w ?_ ?_ ?_ ?_
  · rwa [hL, hn] at key
  · intro a i t
    have := hS a.val a.isLt
    simp only [Bool.and_eq_true, allTo_iff] at this
    have hx := this.2 i.val i.isLt t.val (ZMod.val_lt t)
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    exact hx
  · intro a t ht
    have hv : t.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have := (allTo_iff _ _).mp (h1 a.val a.isLt) t.val (ZMod.val_lt t)
    simp only [Bool.or_eq_true, beq_iff_eq, hv, false_or] at this
    have hc := emod_cast (M := M) this
    have hac : (∑ i, ∑ x, w a i x * w a i (x + t) : ℤ) = autoc W a.val t.val := by
      rw [autoc, sumTo_eq, ← hsum4]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sumTo_eq, ← sum_zmod_val]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [w, ZMod.val_add]; rfl
    rw [hac, hL]
    push_cast at hc ⊢
    rw [sub_eq_zero] at hc
    rw [hc]
  · intro a b hab i j
    have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
    have := (allTo_iff _ _).mp (h2 a.val a.isLt) b.val b.isLt
    simp only [Bool.or_eq_true, beq_iff_eq, hab', false_or, allTo_iff] at this
    have hc := emod_cast (M := M) (by simpa using this i.val i.isLt j.val j.isLt)
    rw [hrs, hrs, hrs, hrs]
    push_cast at hc ⊢
    rw [sub_eq_zero] at hc
    exact hc
  · intro a b hab
    have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
    have := (allTo_iff _ _).mp (h3 a.val a.isLt) b.val b.isLt
    simp only [Bool.or_eq_true, beq_iff_eq, hab', false_or] at this
    have hc := emod_cast (M := M) (by simpa using this)
    have hs : (∑ i : Fin 4, ((∑ t, w a i t) + ∑ t, w b i t) : ℤ)
        = sumTo (fun i => rsum W a.val i + rsum W b.val i) 4 := by
      rw [sumTo_eq, ← hsum4]
      exact Finset.sum_congr rfl (fun i _ => by rw [hrs, hrs])
    rw [hs, hL]
    push_cast at hc ⊢
    linear_combination hc

end Hadamard256
