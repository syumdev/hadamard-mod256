import Hadamard128.Basic

/-!
# Lemma B, algebraic core

Over any commutative ring, with `B Bᵀ = (N-d) I`, `D Bᵀ = -d E`, `D Dᵀ = N I - d E Eᵀ`,
`Pᵀ = -P`, `P Pᵀ = c I` and `c (N-d) = d`, the matrix `D + E P B` has Gram matrix `N I`.
-/

open Matrix

namespace Hadamard128

theorem compose_gram {R : Type*} [CommRing R] {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    (D : Matrix m m R) (E : Matrix m k R) (B : Matrix k m R) (P : Matrix k k R) (N d c : R)
    (hBB : B * Bᵀ = (N - d) • (1 : Matrix k k R)) (hDB : D * Bᵀ = -(d • E))
    (hDD : D * Dᵀ = N • (1 : Matrix m m R) - d • (E * Eᵀ))
    (hskew : Pᵀ = -P) (hPP : P * Pᵀ = c • (1 : Matrix k k R)) (hc : c * (N - d) = d) :
    (D + E * P * B) * (D + E * P * B)ᵀ = N • (1 : Matrix m m R) := by
  have hBD : B * Dᵀ = -(d • Eᵀ) := by
    rw [← transpose_transpose B, ← transpose_mul, hDB, transpose_neg, transpose_smul]
  have expand : (D + E * P * B) * (D + E * P * B)ᵀ
      = D * Dᵀ + E * (P * (B * Dᵀ)) + (D * Bᵀ) * (Pᵀ * Eᵀ)
        + E * (P * (B * Bᵀ) * Pᵀ) * Eᵀ := by
    simp only [transpose_add, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [expand, hBD, hDB, hDD, hBB, hskew]
  have hPP' : P * P = -(c • (1 : Matrix k k R)) := by
    rw [← hPP, hskew, Matrix.mul_neg, neg_neg]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, smul_neg]
  rw [← Matrix.mul_assoc P P, hPP']
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_neg, neg_neg, smul_smul]
  rw [mul_comm (N - d) c, hc]
  abel

end Hadamard128
