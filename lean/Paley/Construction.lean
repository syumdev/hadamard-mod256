import Hadamard128.Basic
import Paley.Jacobsthal

/-!
# Paley I and Paley II Hadamard matrices over an arbitrary finite field

* `paleyI_hadamard`  : `card F ≡ 3 (mod 4)` ⇒ exact Hadamard matrix of order `q + 1`.
* `paleyII_hadamard` : `card F ≡ 1 (mod 4)` ⇒ exact Hadamard matrix of order `2 (q + 1)`.

All matrices are integer matrices; the identities are exact over `ℤ`.
-/

open Matrix Finset Kronecker

namespace Paley

open Hadamard128 (IsPM)

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- An exact Hadamard matrix of order `n` (same shape as `Hadamard128.HadamardExists`). -/
def HadamardExists (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, IsPM H ∧ H * Hᵀ = (n : ℤ) • 1

/-- An exact Hadamard matrix on any finite index type gives `HadamardExists (card ι)`. -/
lemma hadamardExists_of {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) (hpm : IsPM H)
    (hH : H * Hᵀ = (Fintype.card ι : ℤ) • 1) : HadamardExists (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨Matrix.reindex e e H, fun i j => hpm _ _, ?_⟩
  simp only [reindex_apply, transpose_submatrix]
  rw [submatrix_mul_equiv _ _ _ e.symm _, hH]
  ext i j
  simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.symm.injective.eq_iff,
    smul_eq_mul, Fintype.card_fin]

lemma HadamardExists.mh {n : ℕ} (h : HadamardExists n) (M : ℕ) : Hadamard128.MHExists M n := by
  obtain ⟨H, hpm, hH⟩ := h
  exact ⟨H, Hadamard128.IsMH.of_exact M hpm (by simpa using hH)⟩

/-! ### Shared row algebra: `e x z = χ (x - z) + [x = z]` -/

/-- Entries of `I + Q` where `Q x y = χ (x - y)` is the Jacobsthal matrix. -/
def e (x z : F) : ℤ := if x = z then 1 else χ F (x - z)

variable {F}

lemma e_eq (x z : F) : e F x z = χ F (x - z) + if x = z then 1 else 0 := by
  unfold e; split_ifs with h
  · subst h; simp
  · simp

lemma e_pm (x z : F) : e F x z = 1 ∨ e F x z = -1 := by
  unfold e; split_ifs with h
  · exact Or.inl rfl
  · exact chi_pm (sub_ne_zero.mpr h)

lemma e_row_sum (hF : ringChar F ≠ 2) (x : F) : ∑ z, e F x z = 1 := by
  simp only [e_eq, sum_add_distrib, chi_row_sum hF, sum_ite_eq, mem_univ, if_true, zero_add]

lemma e_gram (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (x y : F) :
    ∑ z, e F x z * e F y z = if x = y then (Fintype.card F : ℤ) else -1 := by
  have hsplit : ∀ z, e F x z * e F y z = χ F (x - z) * χ F (y - z) +
      ((if y = z then χ F (x - z) else 0) + (if x = z then χ F (y - z) else 0) +
        (if x = z then (if y = z then (1 : ℤ) else 0) else 0)) := by
    intro z; rw [e_eq, e_eq]; split_ifs <;> ring
  rw [sum_congr rfl (fun z _ => hsplit z), sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_ite_eq, sum_ite_eq, sum_ite_eq, chi_diff_corr hF]
  simp only [mem_univ, if_true]
  by_cases hxy : x = y
  · subst hxy; simp only [if_true, sub_self, chi_zero]; ring
  · have hyx : ¬ y = x := Ne.symm hxy
    simp only [hxy, hyx, if_false]
    rw [chi_swap x y, chi_neg_one_of_three h3]; ring

/-! ### Paley I -/

variable (F)

/-- Paley I matrix on `Option F`: first row `+1`, first column below it `-1`, core `I + Q`. -/
def paleyI : Matrix (Option F) (Option F) ℤ
  | none, _ => 1
  | some _, none => -1
  | some x, some y => e F x y

variable {F}

lemma paleyI_pm : IsPM (paleyI F) := by
  intro i j
  rcases i with _ | x
  · exact Or.inl rfl
  · rcases j with _ | y
    · exact Or.inr rfl
    · exact e_pm x y

theorem paleyI_gram (h3 : Fintype.card F % 4 = 3) :
    paleyI F * (paleyI F)ᵀ = (Fintype.card (Option F) : ℤ) • 1 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_odd (by omega)
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [transpose_apply, Fintype.card_option, Matrix.smul_apply, smul_eq_mul]
  rcases i with _ | x <;> rcases j with _ | y
  · simp [paleyI]; ring
  · simp [paleyI, e_row_sum hF]
  · simp [paleyI, e_row_sum hF]
  · simp only [paleyI, e_gram hF h3, Matrix.one_apply, Option.some.injEq]
    split_ifs <;> push_cast <;> ring

theorem paleyI_hadamard (h3 : Fintype.card F % 4 = 3) : HadamardExists (Fintype.card F + 1) := by
  have := hadamardExists_of (paleyI F) paleyI_pm (paleyI_gram h3)
  simpa using this

/-! ### Paley II -/

variable (F)

/-- The symmetric conference matrix on `Option F` (for `q ≡ 1 mod 4`). -/
def conf : Matrix (Option F) (Option F) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some x, some y => χ F (x - y)

variable {F}

lemma conf_symm (h1 : Fintype.card F % 4 = 1) : (conf F)ᵀ = conf F := by
  ext i j
  rcases i with _ | x <;> rcases j with _ | y <;> simp only [transpose_apply, conf]
  rw [chi_swap y x, chi_neg_one_of_one h1, one_mul]

lemma conf_gram (h1 : Fintype.card F % 4 = 1) :
    conf F * (conf F)ᵀ = (Fintype.card F : ℤ) • 1 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_odd (by omega)
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rcases i with _ | x <;> rcases j with _ | y
  · simp only [conf, mul_zero, one_mul, sum_const, card_univ, mul_one, zero_add,
      Matrix.one_apply, if_true]
    simp
  · simp only [conf, mul_one, one_mul, zero_add, chi_row_sum hF, Matrix.one_apply, reduceCtorEq,
      if_false, mul_zero]
  · simp only [conf, mul_one, one_mul, add_zero, chi_row_sum hF, Matrix.one_apply, reduceCtorEq,
      if_false, mul_zero, zero_mul]
  · simp only [conf, Matrix.one_apply, Option.some.injEq, chi_diff_corr hF, mul_one]
    split_ifs <;> ring

/-- `A = [[1,-1],[-1,-1]]` and `B = [[1,1],[1,-1]]`. -/
def A2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, -1]
def B2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

lemma A2_gram : A2 * A2ᵀ = (2 : ℤ) • 1 := by
  decide
lemma B2_gram : B2 * B2ᵀ = (2 : ℤ) • 1 := by
  decide
lemma AB_skew : B2 * A2ᵀ = -(A2 * B2ᵀ) := by
  decide

variable (F)

/-- Paley II matrix `C ⊗ A + I ⊗ B` on `Option F × Fin 2`. -/
def paleyII : Matrix (Option F × Fin 2) (Option F × Fin 2) ℤ := conf F ⊗ₖ A2 + (1 : Matrix _ _ ℤ) ⊗ₖ B2

variable {F}

lemma paleyII_pm : IsPM (paleyII F) := by
  rintro ⟨i, s⟩ ⟨j, t⟩
  simp only [paleyII, Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply]
  rcases i with _ | x <;> rcases j with _ | y
  · fin_cases s <;> fin_cases t <;> simp [conf, A2, B2]
  · fin_cases s <;> fin_cases t <;> simp [conf, A2, B2]
  · fin_cases s <;> fin_cases t <;> simp [conf, A2, B2]
  · by_cases hxy : x = y
    · subst hxy; fin_cases s <;> fin_cases t <;> simp [conf, A2, B2]
    · have hc := chi_pm (sub_ne_zero.mpr hxy)
      simp only [conf, Option.some.injEq, hxy, if_false, mul_zero, add_zero]
      fin_cases s <;> fin_cases t <;> rcases hc with h | h <;> simp [A2, h]

theorem paleyII_gram (h1 : Fintype.card F % 4 = 1) :
    paleyII F * (paleyII F)ᵀ = (Fintype.card (Option F × Fin 2) : ℤ) • 1 := by
  have ht : (paleyII F)ᵀ = (conf F)ᵀ ⊗ₖ A2ᵀ + (1 : Matrix (Option F) (Option F) ℤ) ⊗ₖ B2ᵀ := by
    rw [paleyII, transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one]
  rw [ht, paleyII, add_mul, mul_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, conf_gram h1, A2_gram, B2_gram, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, conf_symm h1, AB_skew]
  have hz : conf F ⊗ₖ (A2 * B2ᵀ) + conf F ⊗ₖ (-(A2 * B2ᵀ)) = 0 := by
    rw [← kronecker_add, add_neg_cancel, kronecker_zero]
  rw [add_assoc, ← add_assoc (conf F ⊗ₖ (A2 * B2ᵀ)), hz, zero_add, smul_kronecker, kronecker_smul]
  erw [one_kronecker_one]
  rw [smul_smul, ← add_smul]
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  push_cast; ring_nf

theorem paleyII_hadamard (h1 : Fintype.card F % 4 = 1) :
    HadamardExists (2 * (Fintype.card F + 1)) := by
  have := hadamardExists_of (paleyII F) paleyII_pm (paleyII_gram h1)
  simpa [mul_comm] using this

end Paley
