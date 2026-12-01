import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Modular Hadamard matrices

`IsMH M H` : `H` is a square `±1` integer matrix with `H Hᵀ ≡ n I (mod M)` entrywise, where
`n` is the number of rows.  The congruence is stated in `ZMod M` after casting every entry;
`isMH_iff_congr` shows this is exactly the entrywise integer congruence.
-/

open Matrix

namespace Hadamard128

variable {ι κ : Type*}

/-- Every entry is `1` or `-1`. -/
def IsPM (H : Matrix ι κ ℤ) : Prop := ∀ i j, H i j = 1 ∨ H i j = -1

/-- Reduce an integer matrix mod `M`. -/
abbrev modM (M : ℕ) (H : Matrix ι κ ℤ) : Matrix ι κ (ZMod M) := H.map (Int.castRingHom (ZMod M))

lemma modM_mul (M : ℕ) {ν : Type*} [Fintype κ] (H : Matrix ι κ ℤ) (K : Matrix κ ν ℤ) :
    modM M (H * K) = modM M H * modM M K := Matrix.map_mul

lemma modM_transpose (M : ℕ) (H : Matrix ι κ ℤ) : modM M Hᵀ = (modM M H)ᵀ := rfl

lemma modM_smul_one (M : ℕ) [DecidableEq ι] (z : ℤ) :
    modM M (z • (1 : Matrix ι ι ℤ)) = (z : ZMod M) • (1 : Matrix ι ι (ZMod M)) := by
  ext i j
  simp only [modM, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `H` is an `MH_M` matrix: `±1` entries and `H Hᵀ ≡ (card ι) • 1 (mod M)`. -/
structure IsMH (M : ℕ) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) : Prop where
  pm : IsPM H
  gram : modM M H * (modM M H)ᵀ = (Fintype.card ι : ZMod M) • (1 : Matrix ι ι (ZMod M))

/-- An `MH_M(n)` exists. -/
def MHExists (M n : ℕ) : Prop := ∃ H : Matrix (Fin n) (Fin n) ℤ, IsMH M H

/-- The `ZMod` formulation is the entrywise integer congruence `H Hᵀ ≡ n I (mod M)`. -/
lemma isMH_iff_congr (M : ℕ) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) :
    IsMH M H ↔ IsPM H ∧ ∀ i j, (H * Hᵀ) i j ≡ (if i = j then (Fintype.card ι : ℤ) else 0) [ZMOD M] := by
  constructor
  · rintro ⟨hpm, hg⟩
    refine ⟨hpm, fun i j => ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    have := congrFun (congrFun hg i) j
    rw [← modM_transpose, ← modM_mul] at this
    simp only [map_apply, Int.coe_castRingHom, smul_apply, one_apply, smul_eq_mul] at this
    rw [this]; split_ifs with h <;> simp [h, one_apply]
  · rintro ⟨hpm, hc⟩
    refine ⟨hpm, ?_⟩
    ext i j
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (hc i j)
    rw [← modM_transpose, ← modM_mul]
    simp only [map_apply, Int.coe_castRingHom, smul_apply, one_apply, smul_eq_mul]
    rw [this]; split_ifs with h <;> simp [h, one_apply]

/-- Exact Hadamard matrices are `MH_M` for every `M`. -/
lemma IsMH.of_exact (M : ℕ) [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ} (hpm : IsPM H)
    (h : H * Hᵀ = (Fintype.card ι : ℤ) • 1) : IsMH M H := by
  refine ⟨hpm, ?_⟩
  rw [← modM_transpose, ← modM_mul, h]
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [modM, map_apply, smul_apply, one_apply_eq, smul_eq_mul]; simp
  · simp only [modM, map_apply, smul_apply, one_apply_ne hij, smul_eq_mul]; simp [one_apply_ne hij]

section reindex
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Permuting rows and columns (possibly onto a new index type) preserves `MH_M`. -/
lemma IsMH.submatrix {M : ℕ} {H : Matrix ι ι ℤ} (hH : IsMH M H) (e f : κ ≃ ι) :
    IsMH M (H.submatrix e f) := by
  refine ⟨fun i j => hH.pm _ _, ?_⟩
  have hc : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
  have h1 : modM M (H.submatrix e f) = (modM M H).submatrix e f := rfl
  rw [h1, transpose_submatrix, submatrix_mul_equiv _ _ _ f _, hH.gram, hc]
  ext i j
  by_cases hij : i = j <;> simp [one_apply, hij, e.injective.eq_iff]

lemma IsMH.reindex {M : ℕ} {H : Matrix ι ι ℤ} (hH : IsMH M H) (e : ι ≃ κ) :
    IsMH M (Matrix.reindex e e H) := hH.submatrix e.symm e.symm

lemma mhExists_of_isMH {M : ℕ} {H : Matrix ι ι ℤ} (hH : IsMH M H) : MHExists M (Fintype.card ι) :=
  ⟨_, hH.reindex (Fintype.equivFin ι)⟩

/-- Multiplying rows by signs `s` and columns by signs `t` preserves `MH_M`. -/
lemma IsMH.signs {M : ℕ} {H : Matrix ι ι ℤ} (hH : IsMH M H) (s t : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ i, t i = 1 ∨ t i = -1) :
    IsMH M (diagonal s * H * diagonal t) := by
  have sq : ∀ u : ι → ℤ, (∀ i, u i = 1 ∨ u i = -1) → diagonal u * diagonal u = 1 := by
    intro u hu
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rcases hu i with h | h <;> simp [h]
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [mul_diagonal, diagonal_mul]
    rcases hs i with h1 | h1 <;> rcases ht j with h2 | h2 <;> rcases hH.pm i j with h3 | h3 <;>
      simp [h1, h2, h3]
  · rw [← modM_transpose, ← modM_mul]
    have : (diagonal s * H * diagonal t) * (diagonal s * H * diagonal t)ᵀ
        = diagonal s * (H * Hᵀ) * diagonal s := by
      simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal t) (diagonal t), sq t ht, Matrix.one_mul]
    rw [this, modM_mul, modM_mul, modM_mul, modM_transpose, hH.gram, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, ← modM_mul, sq s hs]
    ext i j
    by_cases hij : i = j <;> simp [one_apply, hij]
end reindex

end Hadamard128
