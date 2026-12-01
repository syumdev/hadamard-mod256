import Two.Basic
import L4.Dense

/-!
# Exact dense certificates

`checkHad 0 n B = true` checks every off-diagonal row inner product of the decoded `±1` matrix
is exactly `0` (`% (0 : ℤ)` is the identity).  `checkHad_isMH_gen` is `L4.checkHad_isMH` for an
arbitrary modulus (same proof); with `M = 0` it gives an exact Hadamard matrix, which is two-sided
(`isMH2_of_exact`).
-/

open Matrix Finset

namespace Hadamard256.L4

open Hadamard128 L4Check GSCheck

theorem checkHad_isMH_gen (M n : ℕ) (B : ByteArray) (h : checkHad M n B = true) :
    IsMH M (Hdense B n) := by
  rw [isMH_iff_congr]
  refine ⟨fun i j => ent_pm B n _ _, fun i j => ?_⟩
  rw [checkHad, checkHadR, allTo_iff] at h
  have off : ∀ a b : Fin n, a.val < b.val → (Hdense B n * (Hdense B n)ᵀ) a b ≡ 0 [ZMOD M] := by
    intro a b hab
    have := (allTo_iff _ _).mp (h a.val a.isLt) b.val b.isLt
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with h1 | h1
    · omega
    · rw [← dotR_eq, ← dotF_eq]
      unfold Int.ModEq
      simpa using h1
  by_cases hij : i = j
  · subst hij
    simp only [if_true, Matrix.mul_apply, transpose_apply, Hdense, of_apply, ent_sq, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  · simp only [hij, if_false]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact off i j hlt
    · have hs : (Hdense B n * (Hdense B n)ᵀ) i j = (Hdense B n * (Hdense B n)ᵀ) j i := by
        simp only [Matrix.mul_apply, transpose_apply]
        exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
      rw [hs]; exact off j i hgt

/-- `checkHad 0` certifies an exact Hadamard matrix, hence a two-sided `MH_M` for every `M`. -/
theorem checkHad0_sound2 (M n : ℕ) (B : ByteArray) (h : checkHad 0 n B = true) :
    MH2Exists M n := by
  have h0 := (isMH_iff_congr 0 _).mp (checkHad_isMH_gen 0 n B h)
  have hex : Hdense B n * (Hdense B n)ᵀ = (Fintype.card (Fin n) : ℤ) • 1 := by
    ext i j
    have := h0.2 i j
    simp only [Int.ModEq, Nat.cast_zero, Int.emod_zero] at this
    rw [this]
    simp [Matrix.one_apply]
  have := mh2Exists_of_isMH2 (isMH2_of_exact M h0.1 hex)
  rwa [Fintype.card_fin] at this

end Hadamard256.L4
