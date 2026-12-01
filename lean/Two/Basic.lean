import Hadamard128.Exact
import Paley.Construction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Two-sided modular Hadamard matrices

`IsMH2 M H`: `H` is `±1` with both `H Hᵀ ≡ n I` and `Hᵀ H ≡ n I (mod M)` (entrywise, via
`ZMod M`).  Equivalently `IsMH M H ∧ IsMH M Hᵀ`.  `MH2Exists M n` asks for such an `H` of
order `n`.

* Row-only `MH` does **not** imply the column condition: `rowOnly_not_col` (the addendum's
  `n = M = 256` example: 255 all-ones rows and one row `128 × (+1), 128 × (-1)`).
* An exact Hadamard matrix is two-sided (`isMH2_of_exact`, via `ℚ` and `Matrix.mul_eq_one_comm`).
* Signed row/column permutations and reindexing preserve both Grams.
-/

open Matrix

namespace Hadamard128

variable {ι κ : Type*}

/-- Two-sided `MH_M`: rows and columns. -/
def IsMH2 (M : ℕ) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) : Prop := IsMH M H ∧ IsMH M Hᵀ

/-- A two-sided `MH_M(n)` exists. -/
def MH2Exists (M n : ℕ) : Prop := ∃ H : Matrix (Fin n) (Fin n) ℤ, IsMH2 M H

lemma isPM_transpose {H : Matrix ι κ ℤ} (h : IsPM H) : IsPM Hᵀ := fun i j => h j i

/-- Unfolded form: `±1`, `H Hᵀ ≡ n I` and `Hᵀ H ≡ n I` in `ZMod M`. -/
lemma isMH2_iff (M : ℕ) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) :
    IsMH2 M H ↔ IsPM H ∧
      modM M H * (modM M H)ᵀ = (Fintype.card ι : ZMod M) • 1 ∧
      (modM M H)ᵀ * modM M H = (Fintype.card ι : ZMod M) • 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.pm, h1.gram, ?_⟩
    have := h2.gram
    rwa [modM_transpose, transpose_transpose] at this
  · rintro ⟨hpm, hr, hc⟩
    refine ⟨⟨hpm, hr⟩, ⟨isPM_transpose hpm, ?_⟩⟩
    rw [modM_transpose, transpose_transpose]; exact hc

lemma IsMH2.transpose {M : ℕ} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ} (h : IsMH2 M H) :
    IsMH2 M Hᵀ := ⟨h.2, by rw [transpose_transpose]; exact h.1⟩

/-- Exact Gram identities: `H Hᵀ = c I` over `ℤ` with `c ≠ 0` gives `Hᵀ H = c I`. -/
lemma gram_comm_of_exact [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ} (c : ℤ) (hc : c ≠ 0)
    (h : H * Hᵀ = c • 1) : Hᵀ * H = c • 1 := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hq : H.map f * ((c : ℚ)⁻¹ • (H.map f)ᵀ) = 1 := by
    have : (H * Hᵀ).map f = (c • (1 : Matrix ι ι ℤ)).map f := by rw [h]
    rw [Matrix.map_mul, Matrix.transpose_map] at this
    rw [Matrix.mul_smul, this]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    split_ifs <;> simp [f, hc']
  have hq' := mul_eq_one_comm.mp hq
  rw [Matrix.smul_mul] at hq'
  have : (Hᵀ * H).map f = (c • (1 : Matrix ι ι ℤ)).map f := by
    rw [Matrix.map_mul, Matrix.transpose_map]
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    have e : (H.map f)ᵀ * H.map f = (c : ℚ) • (1 : Matrix ι ι ℚ) := by
      have := congrArg (fun X => (c : ℚ) • X) hq'
      simp only [smul_smul, mul_inv_cancel₀ hc', one_smul] at this
      exact this
    rw [e]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [f]
  exact Matrix.map_injective (Int.cast_injective (α := ℚ)) this

/-- An exact Hadamard matrix is two-sided `MH_M` for every `M`. -/
lemma isMH2_of_exact (M : ℕ) [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ} (hpm : IsPM H)
    (h : H * Hᵀ = (Fintype.card ι : ℤ) • 1) : IsMH2 M H := by
  refine ⟨IsMH.of_exact M hpm h, IsMH.of_exact M (isPM_transpose hpm) ?_⟩
  rw [transpose_transpose]
  by_cases hc : (Fintype.card ι : ℤ) = 0
  · have he : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hc)
    ext i; exact (IsEmpty.false i).elim
  · exact gram_comm_of_exact _ hc h

theorem HadamardExists.mh2 {n : ℕ} (h : HadamardExists n) (M : ℕ) : MH2Exists M n := by
  obtain ⟨H, hpm, hH⟩ := h
  exact ⟨H, isMH2_of_exact M hpm (by simpa using hH)⟩

theorem _root_.Paley.HadamardExists.mh2 {n : ℕ} (h : Paley.HadamardExists n) (M : ℕ) :
    MH2Exists M n := by
  obtain ⟨H, hpm, hH⟩ := h
  exact ⟨H, isMH2_of_exact M hpm (by simpa using hH)⟩

theorem MH2Exists.mh {M n : ℕ} (h : MH2Exists M n) : MHExists M n := by
  obtain ⟨H, hH⟩ := h; exact ⟨H, hH.1⟩

section reindex
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma IsMH2.submatrix {M : ℕ} {H : Matrix ι ι ℤ} (hH : IsMH2 M H) (e f : κ ≃ ι) :
    IsMH2 M (H.submatrix e f) :=
  ⟨hH.1.submatrix e f, by rw [transpose_submatrix]; exact hH.2.submatrix f e⟩

lemma IsMH2.reindex {M : ℕ} {H : Matrix ι ι ℤ} (hH : IsMH2 M H) (e : ι ≃ κ) :
    IsMH2 M (Matrix.reindex e e H) := hH.submatrix e.symm e.symm

lemma mh2Exists_of_isMH2 {M : ℕ} {H : Matrix ι ι ℤ} (hH : IsMH2 M H) :
    MH2Exists M (Fintype.card ι) :=
  ⟨_, hH.reindex (Fintype.equivFin ι)⟩

lemma IsMH2.signs {M : ℕ} {H : Matrix ι ι ℤ} (hH : IsMH2 M H) (s t : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ i, t i = 1 ∨ t i = -1) :
    IsMH2 M (diagonal s * H * diagonal t) := by
  refine ⟨hH.1.signs s t hs ht, ?_⟩
  have : (diagonal s * H * diagonal t)ᵀ = diagonal t * Hᵀ * diagonal s := by
    simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  rw [this]; exact hH.2.signs t s ht hs
end reindex

/-! ### Row-only does not imply column (the addendum's counterexample) -/

/-- `255` all-ones rows and a last row `128 × (+1), 128 × (-1)`. -/
def cex : Matrix (Fin 256) (Fin 256) ℤ :=
  fun i j => if i.val = 255 ∧ 128 ≤ j.val then -1 else 1

lemma cex_pm : IsPM cex := by intro i j; unfold cex; split_ifs <;> simp

lemma cex_sum_sq : ∑ x : Fin 256, ((if 128 ≤ x.val then (-1 : ℤ) else 1) *
    (if 128 ≤ x.val then -1 else 1)) = 256 := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun x _ => by split_ifs <;> norm_num)]
  simp

lemma sum_split (f : ℕ → ℤ) : ∑ x : Fin 256, f x.val
    = ∑ x ∈ Finset.range 128, f x + ∑ x ∈ Finset.range 128, f (128 + x) := by
  rw [Fin.sum_univ_eq_sum_range f 256, ← Finset.sum_range_add]

lemma cex_sum_half : ∑ x : Fin 256, (if 128 ≤ x.val then (-1 : ℤ) else 1) = 0 := by
  rw [sum_split (fun x => if 128 ≤ x then (-1 : ℤ) else 1)]
  have h1 : ∑ x ∈ Finset.range 128, (if 128 ≤ x then (-1 : ℤ) else 1) = 128 := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun x hx => by
        rw [Finset.mem_range] at hx; rw [if_neg (by omega)])]
    simp
  have h2 : ∑ x ∈ Finset.range 128, (if 128 ≤ 128 + x then (-1 : ℤ) else 1) = -128 := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun x _ => by rw [if_pos (by omega)])]
    simp
  simp only [h1, h2]; norm_num

lemma cex_row_gram (i k : Fin 256) :
    (cex * cexᵀ) i k = if i = k then 256 else if i.val = 255 ∨ k.val = 255 then 0 else 256 := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, cex]
  by_cases hi : i.val = 255 <;> by_cases hk : k.val = 255
  · have : i = k := Fin.ext (by omega)
    subst this
    simp only [hi, true_and, if_true]
    exact cex_sum_sq
  · have hne : i ≠ k := fun h => hk (h ▸ hi)
    simp only [hi, hk, true_and, false_and, hne, true_or, ite_true, ite_false, mul_one]
    exact cex_sum_half
  · have hne : i ≠ k := fun h => hi (h ▸ hk)
    simp only [hi, hk, true_and, false_and, hne, or_true, ite_true, ite_false, one_mul]
    exact cex_sum_half
  · simp only [hi, hk, false_and, ite_false, or_self, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    split_ifs <;> rfl

/-- The counterexample is a row-`MH_256` matrix. -/
theorem cex_isMH : IsMH 256 cex := by
  rw [isMH_iff_congr]
  refine ⟨cex_pm, fun i k => ?_⟩
  rw [cex_row_gram]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  split_ifs <;> rfl

/-- Columns `0` and `128` of the counterexample have inner product `254`. -/
theorem cex_col : (cexᵀ * cex) 0 128 = 254 := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, cex]
  have e : ∀ x : Fin 256, ((if x.val = 255 ∧ 128 ≤ (0 : Fin 256).val then (-1 : ℤ) else 1) *
      (if x.val = 255 ∧ 128 ≤ (128 : Fin 256).val then -1 else 1)) = 1 - 2 * (if x.val = 255 then 1 else 0) := by
    intro x
    have h0 : ¬ (128 ≤ (0 : Fin 256).val) := by decide
    have h1 : 128 ≤ (128 : Fin 256).val := by decide
    by_cases hx : x.val = 255 <;> simp [hx]
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have : ∑ x : Fin 256, (if x.val = 255 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single (255 : Fin 256)]
    · rfl
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
    · simp
  rw [this]; simp

/-- **Row-only `MH` does not imply column `MH`**: `cex` is `MH_256` but `cexᵀ` is not. -/
theorem rowOnly_not_col : IsMH 256 cex ∧ ¬ IsMH 256 cexᵀ := by
  refine ⟨cex_isMH, fun h => ?_⟩
  have := ((isMH_iff_congr 256 _).mp h).2 0 128
  rw [transpose_transpose, cex_col] at this
  simp only [Fintype.card_fin] at this
  revert this; decide

/-- In particular the implication `IsMH M H → IsMH2 M H` fails for `M = 256`. -/
theorem not_mh_imp_mh2 : ¬ (∀ H : Matrix (Fin 256) (Fin 256) ℤ, IsMH 256 H → IsMH2 256 H) :=
  fun h => rowOnly_not_col.2 (h cex cex_isMH).2

end Hadamard128
