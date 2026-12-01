import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# The quadratic character of a finite field: sums and the Jacobsthal correlation

For a finite field `F` of odd characteristic with quadratic character `χ` (values in `ℤ`):

* `chi_sum` : `∑ x, χ x = 0`
* `jacobsthal` : `∑ x, χ x * χ (x + a) = -1` for `a ≠ 0`
* `chi_diff_corr` : `∑ z, χ (x - z) * χ (y - z) = if x = y then q - 1 else -1`
* `chi_neg_one_of_three` / `chi_neg_one_of_one` : `χ (-1) = -1` if `q ≡ 3 (mod 4)`,
  `χ (-1) = 1` if `q ≡ 1 (mod 4)`.
-/

namespace Paley

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The quadratic character as an integer-valued function. -/
abbrev χ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) : ℤ := quadraticChar F x

omit [DecidableEq F] in
lemma ringChar_ne_two_of_odd (h : Fintype.card F % 2 = 1) : ringChar F ≠ 2 := by
  intro h2
  have := FiniteField.even_card_of_char_two h2
  omega

lemma chi_zero : χ F 0 = 0 := quadraticChar_zero

lemma chi_mul (x y : F) : χ F (x * y) = χ F x * χ F y := map_mul _ x y

lemma chi_one : χ F 1 = 1 := map_one _

lemma chi_sq {x : F} (hx : x ≠ 0) : χ F x * χ F x = 1 := by
  have := quadraticChar_sq_one hx
  simpa [sq] using this

lemma chi_pm {x : F} (hx : x ≠ 0) : χ F x = 1 ∨ χ F x = -1 := quadraticChar_dichotomy hx

lemma chi_sum (hF : ringChar F ≠ 2) : ∑ x : F, χ F x = 0 := quadraticChar_sum_zero hF

/-- **Jacobsthal correlation.** For `a ≠ 0`, `∑ x, χ x χ (x + a) = -1`. -/
theorem jacobsthal (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    ∑ x : F, χ F x * χ F (x + a) = -1 := by
  -- For `x ≠ 0`: `χ x χ (x + a) = χ x χ x χ (1 + a x⁻¹) = χ (1 + a x⁻¹)`; for `x = 0` the left
  -- side is `0` while `χ (1 + a 0⁻¹) = χ 1 = 1`.
  have key : ∀ x : F, χ F x * χ F (x + a) = χ F (1 + a * x⁻¹) - if x = 0 then 1 else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have : x + a = x * (1 + a * x⁻¹) := by field_simp
      rw [this, chi_mul, ← mul_assoc, chi_sq hx, one_mul, if_neg hx, sub_zero]
  have hbij : Function.Bijective (fun x : F => 1 + a * x⁻¹) := by
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    simp only [add_right_inj, mul_right_inj' ha, inv_inj] at hxy
    exact hxy
  rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_sub_distrib,
    Function.Bijective.sum_comp hbij (fun y => χ F y), chi_sum hF]
  simp

/-- Correlation of shifted rows of the Jacobsthal matrix `Q x y = χ (x - y)`. -/
theorem chi_diff_corr (hF : ringChar F ≠ 2) (x y : F) :
    ∑ z : F, χ F (x - z) * χ F (y - z) = if x = y then (Fintype.card F : ℤ) - 1 else -1 := by
  -- substitute `z = x - w`
  have hsub : ∑ z : F, χ F (x - z) * χ F (y - z) = ∑ w : F, χ F w * χ F (w + (y - x)) := by
    rw [← Function.Bijective.sum_comp (Equiv.subLeft x).bijective]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    congr 2; ring
  rw [hsub]
  split_ifs with hxy
  · subst hxy
    simp only [sub_self, add_zero]
    have : ∀ w : F, χ F w * χ F w = if w = 0 then 0 else 1 := by
      intro w; split_ifs with hw
      · subst hw; simp
      · exact chi_sq hw
    have e : ∀ w : F, (if w = 0 then (0 : ℤ) else 1) = 1 - if w = 0 then 1 else 0 := by
      intro w; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun w _ => this w), Finset.sum_congr rfl (fun w _ => e w),
      Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (0 : F)]
    simp
  · exact jacobsthal hF (sub_ne_zero.mpr (Ne.symm hxy))

lemma chi_neg_one_of_three (h : Fintype.card F % 4 = 3) : χ F (-1) = -1 := by
  have hns : ¬ IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff]; omega
  exact quadraticChar_neg_one_iff_not_isSquare.mpr hns

lemma chi_neg_one_of_one (h : Fintype.card F % 4 = 1) : χ F (-1) = 1 := by
  have hs : IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff]; omega
  exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hs

lemma chi_swap (x y : F) : χ F (y - x) = χ F (-1) * χ F (x - y) := by
  rw [← chi_mul]; congr 1; ring

lemma chi_row_sum (hF : ringChar F ≠ 2) (x : F) : ∑ z : F, χ F (x - z) = 0 := by
  exact (Function.Bijective.sum_comp (Equiv.subLeft x).bijective (χ F)).trans (chi_sum hF)

lemma chi_col_sum (hF : ringChar F ≠ 2) (y : F) : ∑ z : F, χ F (z - y) = 0 := by
  exact (Function.Bijective.sum_comp (Equiv.subRight y).bijective (χ F)).trans (chi_sum hF)

end Paley
