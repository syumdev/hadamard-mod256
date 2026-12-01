import Hadamard128.Basic

/-!
# Realifications (UNIVERSAL256_PROOF §5.4)

* `conference_realify`: a symmetric integer matrix `C` with zero diagonal, `±1` off the diagonal
  and `C Cᵀ ≡ (s - 1) I (mod 128)` (`s = |ι|`) gives the `±1` matrix
  `[[C + I, C - I], [C - I, -C - I]]` with Gram `≡ 2s I (mod 256)`: an `MH_256(2s)`.
* `complex_realify`: `U = X + iY` with exactly one of `X, Y` equal to `±1` at every position,
  `X Xᵀ + Y Yᵀ ≡ s I` and `X Yᵀ - Y Xᵀ ≡ 0 (mod 128)` (i.e. `U U* ≡ s I`), gives
  `[[X - Y, X + Y], [X + Y, Y - X]]` with Gram `≡ 2s I (mod 256)`.
Both are exact integer identities (Gram = 2 · realification) reduced mod 256.
-/

open Matrix

namespace Hadamard256

open Hadamard128

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If every entry of `M` is `≡ 0 (mod 128)`, then every entry of `2 M` is `≡ 0 (mod 256)`. -/
lemma two_mul_mod (a b : ℤ) (h : a ≡ b [ZMOD 128]) : 2 * a ≡ 2 * b [ZMOD 256] := by
  have := Int.ModEq.mul_left' (c := 2) h
  simpa [show (2 : ℤ) * 128 = 256 by norm_num] using this

theorem conference_realify (C : Matrix ι ι ℤ) (hsym : Cᵀ = C) (hdiag : ∀ i, C i i = 0)
    (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (hgram : ∀ i j, (C * Cᵀ) i j ≡ (if i = j then (Fintype.card ι : ℤ) - 1 else 0) [ZMOD 128]) :
    IsMH 256 (fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) := by
  rw [isMH_iff_congr]
  refine ⟨?_, ?_⟩
  · have pm : ∀ i j, (C + 1) i j = 1 ∨ (C + 1) i j = -1 := by
      intro i j
      by_cases h : i = j
      · subst h; simp [hdiag]
      · rcases hoff i j h with h' | h' <;> simp [h', h, Matrix.one_apply]
    have pm2 : ∀ i j, (C - 1) i j = 1 ∨ (C - 1) i j = -1 := by
      intro i j
      by_cases h : i = j
      · subst h; simp [hdiag]
      · rcases hoff i j h with h' | h' <;> simp [h', h, Matrix.one_apply]
    rintro (i | i) (j | j)
    · exact pm i j
    · exact pm2 i j
    · exact pm2 i j
    · rcases pm i j with h | h
      · right; simp only [fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.neg_apply]
        simp only [Matrix.add_apply] at h; linarith
      · left; simp only [fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.neg_apply]
        simp only [Matrix.add_apply] at h; linarith
  · -- exact Gram: [[2(C Cᵀ + I), 0], [0, 2(C Cᵀ + I)]]
    have hCC : C * C = C * Cᵀ := by rw [hsym]
    have g : (fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) *
        (fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1))ᵀ =
        fromBlocks (2 • (C * Cᵀ + 1)) 0 0 (2 • (C * Cᵀ + 1)) := by
      rw [fromBlocks_transpose, fromBlocks_multiply]
      simp only [transpose_add, transpose_sub, transpose_neg, transpose_one, hsym]
      congr 1 <;> simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, two_smul] <;> abel
    rintro (i | i) (j | j) <;> rw [g] <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.one_apply, smul_eq_mul,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, Fintype.card_sum]
    · have h := two_mul_mod _ _ ((hgram i j).add_right (if i = j then 1 else 0))
      refine h.trans ?_
      split_ifs <;> simp; ring_nf; rfl
    · rfl
    · rfl
    · have h := two_mul_mod _ _ ((hgram i j).add_right (if i = j then 1 else 0))
      refine h.trans ?_
      split_ifs <;> simp; ring_nf; rfl

theorem complex_realify (X Y : Matrix ι ι ℤ)
    (hxy : ∀ i j, (X i j = 0 ∧ (Y i j = 1 ∨ Y i j = -1)) ∨ (Y i j = 0 ∧ (X i j = 1 ∨ X i j = -1)))
    (hre : ∀ i j, (X * Xᵀ + Y * Yᵀ) i j ≡ (if i = j then (Fintype.card ι : ℤ) else 0) [ZMOD 128])
    (him : ∀ i j, (X * Yᵀ - Y * Xᵀ) i j ≡ 0 [ZMOD 128]) :
    IsMH 256 (fromBlocks (X - Y) (X + Y) (X + Y) (Y - X) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) := by
  rw [isMH_iff_congr]
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) <;>
      rcases hxy i j with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
      simp [h1, h2]
  · have g : (fromBlocks (X - Y) (X + Y) (X + Y) (Y - X) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) *
        (fromBlocks (X - Y) (X + Y) (X + Y) (Y - X))ᵀ =
        fromBlocks (2 • (X * Xᵀ + Y * Yᵀ)) (2 • (X * Yᵀ - Y * Xᵀ))
          (-(2 • (X * Yᵀ - Y * Xᵀ))) (2 • (X * Xᵀ + Y * Yᵀ)) := by
      rw [fromBlocks_transpose, fromBlocks_multiply]
      simp only [transpose_add, transpose_sub]
      congr 1 <;> simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        two_smul, neg_add, neg_sub] <;> abel
    rintro (i | i) (j | j) <;> rw [g] <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, if_false, Fintype.card_sum]
    · refine (two_mul_mod _ _ (hre i j)).trans ?_
      split_ifs <;> simp; ring_nf; rfl
    · simpa using two_mul_mod _ _ (him i j)
    · simpa using (two_mul_mod _ _ (him i j)).neg
    · refine (two_mul_mod _ _ (hre i j)).trans ?_
      split_ifs <;> simp; ring_nf; rfl

end Hadamard256
