import Hadamard128.GS
import Hadamard128.Exact
import CW.Circ

/-!
# The Cooper–Wallis construction

Let `x₀,…,x₃ : G → ℤ` be **T-sequences** on a finite abelian group `G` of order `t`:
entries in `{-1,0,1}` with disjoint supports covering `G`, and `∑ C_r C_rᵀ = t I` for
`C_r = circulant x_r`.  The four Goethals–Seidel arrays

```
E₀ = GS(C₀, C₁, C₂, C₃),   E₁ = GS(C₁, -C₀, C₃, -C₂),
E₂ = GS(C₂, -C₃, -C₀, C₁), E₃ = GS(C₃, C₂, -C₁, -C₀)
```

(with the reversal `rev` as `R`) satisfy `E_k E_kᵀ = t I` and `E_k E_lᵀ + E_l E_kᵀ = 0` (`k ≠ l`).
If `W₀,…,W₃` are ±1 matrices of order `w` that are pairwise amicable
(`W_k W_lᵀ = W_l W_kᵀ`) with `∑ W_k W_kᵀ = 4w I`, then `H = ∑ E_k ⊗ W_k` is an exact
Hadamard matrix of order `4tw` (`cw_gram`, `cw_hadamard`).  The ±1 property of `H` is reduced
to the one-hot pattern of the `E_k`, a finite statement checked per `t`.
-/

open Matrix
open scoped Kronecker

namespace Hadamard256CW
open Hadamard128

set_option linter.unusedSectionVars false

section circ
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `X` is group-developed over `G`. -/
def IsCirc (X : Matrix G G ℤ) : Prop := ∃ u : G → ℤ, X = circulant u

lemma isCirc_circ (u : G → ℤ) : IsCirc (circulant u) := ⟨u, rfl⟩

lemma IsCirc.add {X Y : Matrix G G ℤ} (hX : IsCirc X) (hY : IsCirc Y) : IsCirc (X + Y) := by
  obtain ⟨u, rfl⟩ := hX; obtain ⟨v, rfl⟩ := hY; exact ⟨u + v, (circulant_add u v).symm⟩

lemma IsCirc.neg {X : Matrix G G ℤ} (hX : IsCirc X) : IsCirc (-X) := by
  obtain ⟨u, rfl⟩ := hX; exact ⟨-u, (circulant_neg u).symm⟩

lemma IsCirc.transpose {X : Matrix G G ℤ} (hX : IsCirc X) : IsCirc Xᵀ := by
  obtain ⟨u, rfl⟩ := hX; exact ⟨_, circ_transpose u⟩

lemma IsCirc.comm {X Y : Matrix G G ℤ} (hX : IsCirc X) (hY : IsCirc Y) : X * Y = Y * X := by
  obtain ⟨u, rfl⟩ := hX; obtain ⟨v, rfl⟩ := hY; exact circ_comm u v

lemma IsCirc.mul_rev {X : Matrix G G ℤ} (hX : IsCirc X) : X * rev ℤ G = rev ℤ G * Xᵀ := by
  obtain ⟨u, rfl⟩ := hX; exact circ_mul_rev u

/-- The Goethals–Seidel array of four group-developed letters. -/
theorem gs_circ_gram {a b c d : Matrix G G ℤ} (ha : IsCirc a) (hb : IsCirc b) (hc : IsCirc c)
    (hd : IsCirc d) (m : ℤ) (hsum : a * aᵀ + b * bᵀ + c * cᵀ + d * dᵀ = m • 1) :
    gsArray a b c d (rev ℤ G) * (gsArray a b c d (rev ℤ G))ᵀ = m • 1 := by
  have hall : ∀ X ∈ ({a, b, c, d, aᵀ, bᵀ, cᵀ, dᵀ} : Set (Matrix G G ℤ)), IsCirc X := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [ha, hb, hc, hd, ha.transpose, hb.transpose, hc.transpose, hd.transpose]
  exact gs_gram a b c d (rev ℤ G) m (rev_mul_rev (α := ℤ) (G := G)) (rev_transpose (α := ℤ) (G := G))
    ha.mul_rev hb.mul_rev hc.mul_rev hd.mul_rev
    (fun X hX Y hY => (hall X hX).comm (hall Y hY)) hsum

end circ

section linear
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma gsArray_add (a b c d a' b' c' d' R : Matrix ι ι ℤ) :
    gsArray a b c d R + gsArray a' b' c' d' R = gsArray (a + a') (b + b') (c + c') (d + d') R := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.add_apply, gsArray]
  fin_cases p <;> fin_cases q <;>
    simp [gsBlocks, add_mul, transpose_add, Matrix.add_apply, Matrix.neg_apply] <;> ring

end linear

/-- From `(E+F)(E+F)ᵀ = 2tI`, `EEᵀ = FFᵀ = tI` we get `EFᵀ + FEᵀ = 0`. -/
lemma cross_of_sum {ν : Type*} [Fintype ν] [DecidableEq ν] (t : ℤ) (E F : Matrix ν ν ℤ)
    (hE : E * Eᵀ = t • 1) (hF : F * Fᵀ = t • 1) (hEF : (E + F) * (E + F)ᵀ = (2 * t) • 1) :
    E * Fᵀ + F * Eᵀ = 0 := by
  have h : (E + F) * (E + F)ᵀ = E * Eᵀ + F * Fᵀ + (E * Fᵀ + F * Eᵀ) := by
    rw [transpose_add, add_mul, mul_add, mul_add]; abel
  rw [h, hE, hF, two_mul, add_smul] at hEF
  simpa using hEF

section tmat
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The four letters of `E_k` (rows of the table in the module docstring). -/
def E0 (C : Fin 4 → Matrix G G ℤ) := gsArray (C 0) (C 1) (C 2) (C 3) (rev ℤ G)
def E1 (C : Fin 4 → Matrix G G ℤ) := gsArray (C 1) (-C 0) (C 3) (-C 2) (rev ℤ G)
def E2 (C : Fin 4 → Matrix G G ℤ) := gsArray (C 2) (-C 3) (-C 0) (C 1) (rev ℤ G)
def E3 (C : Fin 4 → Matrix G G ℤ) := gsArray (C 3) (C 2) (-C 1) (-C 0) (rev ℤ G)

variable (C : Fin 4 → Matrix G G ℤ) (hC : ∀ r, IsCirc (C r)) (t : ℤ)
  (hT : C 0 * (C 0)ᵀ + C 1 * (C 1)ᵀ + C 2 * (C 2)ᵀ + C 3 * (C 3)ᵀ = t • 1)
include hC hT

lemma E0_gram : E0 C * (E0 C)ᵀ = t • 1 := gs_circ_gram (hC 0) (hC 1) (hC 2) (hC 3) t hT

lemma E1_gram : E1 C * (E1 C)ᵀ = t • 1 :=
  gs_circ_gram (hC 1) (hC 0).neg (hC 3) (hC 2).neg t (by
    simp only [transpose_neg, neg_mul_neg]; rw [← hT]; abel)

lemma E2_gram : E2 C * (E2 C)ᵀ = t • 1 :=
  gs_circ_gram (hC 2) (hC 3).neg (hC 0).neg (hC 1) t (by
    simp only [transpose_neg, neg_mul_neg]; rw [← hT]; abel)

lemma E3_gram : E3 C * (E3 C)ᵀ = t • 1 :=
  gs_circ_gram (hC 3) (hC 2) (hC 1).neg (hC 0).neg t (by
    simp only [transpose_neg, neg_mul_neg]; rw [← hT]; abel)

lemma E01_cross : E0 C * (E1 C)ᵀ + E1 C * (E0 C)ᵀ = 0 := by
  refine cross_of_sum t _ _ (E0_gram C hC t hT) (E1_gram C hC t hT) ?_
  rw [E0, E1, gsArray_add]
  refine gs_circ_gram ((hC 0).add (hC 1)) ((hC 1).add (hC 0).neg) ((hC 2).add (hC 3))
    ((hC 3).add (hC 2).neg) _ ?_
  simp only [transpose_add, transpose_neg, add_mul, mul_add, neg_mul, mul_neg]
  rw [two_mul, add_smul, ← hT]; abel

lemma E02_cross : E0 C * (E2 C)ᵀ + E2 C * (E0 C)ᵀ = 0 := by
  refine cross_of_sum t _ _ (E0_gram C hC t hT) (E2_gram C hC t hT) ?_
  rw [E0, E2, gsArray_add]
  refine gs_circ_gram ((hC 0).add (hC 2)) ((hC 1).add (hC 3).neg) ((hC 2).add (hC 0).neg)
    ((hC 3).add (hC 1)) _ ?_
  simp only [transpose_add, transpose_neg, add_mul, mul_add, neg_mul, mul_neg]
  rw [two_mul, add_smul, ← hT]; abel

lemma E03_cross : E0 C * (E3 C)ᵀ + E3 C * (E0 C)ᵀ = 0 := by
  refine cross_of_sum t _ _ (E0_gram C hC t hT) (E3_gram C hC t hT) ?_
  rw [E0, E3, gsArray_add]
  refine gs_circ_gram ((hC 0).add (hC 3)) ((hC 1).add (hC 2)) ((hC 2).add (hC 1).neg)
    ((hC 3).add (hC 0).neg) _ ?_
  simp only [transpose_add, transpose_neg, add_mul, mul_add, neg_mul, mul_neg]
  rw [two_mul, add_smul, ← hT]; abel

lemma E12_cross : E1 C * (E2 C)ᵀ + E2 C * (E1 C)ᵀ = 0 := by
  refine cross_of_sum t _ _ (E1_gram C hC t hT) (E2_gram C hC t hT) ?_
  rw [E1, E2, gsArray_add]
  refine gs_circ_gram ((hC 1).add (hC 2)) ((hC 0).neg.add (hC 3).neg) ((hC 3).add (hC 0).neg)
    ((hC 2).neg.add (hC 1)) _ ?_
  simp only [transpose_add, transpose_neg, add_mul, mul_add, neg_mul, mul_neg]
  rw [two_mul, add_smul, ← hT]; abel

lemma E13_cross : E1 C * (E3 C)ᵀ + E3 C * (E1 C)ᵀ = 0 := by
  refine cross_of_sum t _ _ (E1_gram C hC t hT) (E3_gram C hC t hT) ?_
  rw [E1, E3, gsArray_add]
  refine gs_circ_gram ((hC 1).add (hC 3)) ((hC 0).neg.add (hC 2)) ((hC 3).add (hC 1).neg)
    ((hC 2).neg.add (hC 0).neg) _ ?_
  simp only [transpose_add, transpose_neg, add_mul, mul_add, neg_mul, mul_neg]
  rw [two_mul, add_smul, ← hT]; abel

lemma E23_cross : E2 C * (E3 C)ᵀ + E3 C * (E2 C)ᵀ = 0 := by
  refine cross_of_sum t _ _ (E2_gram C hC t hT) (E3_gram C hC t hT) ?_
  rw [E2, E3, gsArray_add]
  refine gs_circ_gram ((hC 2).add (hC 3)) ((hC 3).neg.add (hC 2)) ((hC 0).neg.add (hC 1).neg)
    ((hC 1).add (hC 0).neg) _ ?_
  simp only [transpose_add, transpose_neg, add_mul, mul_add, neg_mul, mul_neg]
  rw [two_mul, add_smul, ← hT]; abel

end tmat

section kron
variable {ν κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

lemma kron_mul_kronT (A C : Matrix ν ν ℤ) (B D : Matrix κ κ ℤ) :
    (A ⊗ₖ B) * (C ⊗ₖ D)ᵀ = (A * Cᵀ) ⊗ₖ (B * Dᵀ) := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul]

/-- The Kronecker sum `∑ E_k ⊗ W_k` with anti-amicable `E` and amicable `W`. -/
theorem kron4_gram (E0 E1 E2 E3 : Matrix ν ν ℤ) (W0 W1 W2 W3 : Matrix κ κ ℤ) (t s : ℤ)
    (h0 : E0 * E0ᵀ = t • 1) (h1 : E1 * E1ᵀ = t • 1) (h2 : E2 * E2ᵀ = t • 1) (h3 : E3 * E3ᵀ = t • 1)
    (x01 : E0 * E1ᵀ + E1 * E0ᵀ = 0) (x02 : E0 * E2ᵀ + E2 * E0ᵀ = 0)
    (x03 : E0 * E3ᵀ + E3 * E0ᵀ = 0) (x12 : E1 * E2ᵀ + E2 * E1ᵀ = 0)
    (x13 : E1 * E3ᵀ + E3 * E1ᵀ = 0) (x23 : E2 * E3ᵀ + E3 * E2ᵀ = 0)
    (a01 : W1 * W0ᵀ = W0 * W1ᵀ) (a02 : W2 * W0ᵀ = W0 * W2ᵀ) (a03 : W3 * W0ᵀ = W0 * W3ᵀ)
    (a12 : W2 * W1ᵀ = W1 * W2ᵀ) (a13 : W3 * W1ᵀ = W1 * W3ᵀ) (a23 : W3 * W2ᵀ = W2 * W3ᵀ)
    (hW : W0 * W0ᵀ + W1 * W1ᵀ + W2 * W2ᵀ + W3 * W3ᵀ = s • 1) :
    let H := E0 ⊗ₖ W0 + E1 ⊗ₖ W1 + E2 ⊗ₖ W2 + E3 ⊗ₖ W3
    H * Hᵀ = (t * s) • 1 := by
  intro H
  have pair : ∀ (A B : Matrix ν ν ℤ) (P Q : Matrix κ κ ℤ), A * Bᵀ + B * Aᵀ = 0 →
      Q * Pᵀ = P * Qᵀ → (A * Bᵀ) ⊗ₖ (P * Qᵀ) + (B * Aᵀ) ⊗ₖ (Q * Pᵀ) = 0 := by
    intro A B P Q hx ha
    rw [ha, ← add_kronecker, hx, zero_kronecker]
  have e : H * Hᵀ =
      ((E0 * E0ᵀ) ⊗ₖ (W0 * W0ᵀ) + (E1 * E1ᵀ) ⊗ₖ (W1 * W1ᵀ) + (E2 * E2ᵀ) ⊗ₖ (W2 * W2ᵀ)
        + (E3 * E3ᵀ) ⊗ₖ (W3 * W3ᵀ))
      + ((E0 * E1ᵀ) ⊗ₖ (W0 * W1ᵀ) + (E1 * E0ᵀ) ⊗ₖ (W1 * W0ᵀ))
      + ((E0 * E2ᵀ) ⊗ₖ (W0 * W2ᵀ) + (E2 * E0ᵀ) ⊗ₖ (W2 * W0ᵀ))
      + ((E0 * E3ᵀ) ⊗ₖ (W0 * W3ᵀ) + (E3 * E0ᵀ) ⊗ₖ (W3 * W0ᵀ))
      + ((E1 * E2ᵀ) ⊗ₖ (W1 * W2ᵀ) + (E2 * E1ᵀ) ⊗ₖ (W2 * W1ᵀ))
      + ((E1 * E3ᵀ) ⊗ₖ (W1 * W3ᵀ) + (E3 * E1ᵀ) ⊗ₖ (W3 * W1ᵀ))
      + ((E2 * E3ᵀ) ⊗ₖ (W2 * W3ᵀ) + (E3 * E2ᵀ) ⊗ₖ (W3 * W2ᵀ)) := by
    simp only [H, transpose_add, add_mul, mul_add, kron_mul_kronT]; abel
  rw [e, pair _ _ _ _ x01 a01, pair _ _ _ _ x02 a02, pair _ _ _ _ x03 a03, pair _ _ _ _ x12 a12,
    pair _ _ _ _ x13 a13, pair _ _ _ _ x23 a23, h0, h1, h2, h3]
  simp only [add_zero]
  rw [← kronecker_add, ← kronecker_add, ← kronecker_add, hW, smul_kronecker, kronecker_smul,
    one_kronecker_one, smul_smul]

end kron

/-- One nonzero among four integers, and that one is a sign. -/
def OneHot (a b c d : ℤ) : Prop :=
  ((a = 1 ∨ a = -1) ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ (b = 1 ∨ b = -1) ∧ c = 0 ∧ d = 0) ∨
  (a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = -1) ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ (d = 1 ∨ d = -1))

instance (a b c d : ℤ) : Decidable (OneHot a b c d) := by unfold OneHot; infer_instance

lemma OneHot.pm {a b c d p q r s : ℤ} (h : OneHot a b c d) (hp : p = 1 ∨ p = -1)
    (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1) :
    a * p + b * q + c * r + d * s = 1 ∨ a * p + b * q + c * r + d * s = -1 := by
  rcases h with ⟨ha, rfl, rfl, rfl⟩ | ⟨rfl, hb, rfl, rfl⟩ | ⟨rfl, rfl, hc, rfl⟩ | ⟨rfl, rfl, rfl, hd⟩
  · rcases ha with rfl | rfl <;> rcases hp with rfl | rfl <;> norm_num
  · rcases hb with rfl | rfl <;> rcases hq with rfl | rfl <;> norm_num
  · rcases hc with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num
  · rcases hd with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

section main
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Cooper–Wallis.** T-sequences on `G` (as circulant letters `C`) and four amicable ±1
matrices `W` of order `w` with `∑ W Wᵀ = 4w I` give an exact Hadamard matrix of order
`4 · |G| · w`. -/
theorem cw_hadamard (C : Fin 4 → Matrix G G ℤ) (hC : ∀ r, IsCirc (C r))
    (hT : C 0 * (C 0)ᵀ + C 1 * (C 1)ᵀ + C 2 * (C 2)ᵀ + C 3 * (C 3)ᵀ = (Fintype.card G : ℤ) • 1)
    (hE : ∀ u v, OneHot (E0 C u v) (E1 C u v) (E2 C u v) (E3 C u v))
    (W0 W1 W2 W3 : Matrix κ κ ℤ) (p0 : IsPM W0) (p1 : IsPM W1) (p2 : IsPM W2) (p3 : IsPM W3)
    (a01 : W1 * W0ᵀ = W0 * W1ᵀ) (a02 : W2 * W0ᵀ = W0 * W2ᵀ) (a03 : W3 * W0ᵀ = W0 * W3ᵀ)
    (a12 : W2 * W1ᵀ = W1 * W2ᵀ) (a13 : W3 * W1ᵀ = W1 * W3ᵀ) (a23 : W3 * W2ᵀ = W2 * W3ᵀ)
    (hW : W0 * W0ᵀ + W1 * W1ᵀ + W2 * W2ᵀ + W3 * W3ᵀ = (4 * Fintype.card κ : ℤ) • 1) :
    HadamardExists (4 * Fintype.card G * Fintype.card κ) := by
  set t : ℤ := (Fintype.card G : ℤ)
  let H := E0 C ⊗ₖ W0 + E1 C ⊗ₖ W1 + E2 C ⊗ₖ W2 + E3 C ⊗ₖ W3
  have hg : H * Hᵀ = (t * (4 * Fintype.card κ : ℤ)) • 1 :=
    kron4_gram _ _ _ _ W0 W1 W2 W3 t _ (E0_gram C hC t hT) (E1_gram C hC t hT) (E2_gram C hC t hT)
      (E3_gram C hC t hT) (E01_cross C hC t hT) (E02_cross C hC t hT) (E03_cross C hC t hT)
      (E12_cross C hC t hT) (E13_cross C hC t hT) (E23_cross C hC t hT) a01 a02 a03 a12 a13 a23 hW
  have hpm : IsPM H := by
    intro u v
    simp only [H, Matrix.add_apply, kroneckerMap_apply]
    exact (hE u.1 v.1).pm (p0 _ _) (p1 _ _) (p2 _ _) (p3 _ _)
  have hcard : Fintype.card ((Fin 4 × G) × κ) = 4 * Fintype.card G * Fintype.card κ := by
    simp [Fintype.card_prod]
  let e : (Fin 4 × G) × κ ≃ Fin (4 * Fintype.card G * Fintype.card κ) :=
    Fintype.equivFinOfCardEq hcard
  refine ⟨Matrix.reindex e e H, fun i j => hpm _ _, ?_⟩
  have hr : Matrix.reindex e e H * (Matrix.reindex e e H)ᵀ = Matrix.reindex e e (H * Hᵀ) := by
    simp only [reindex_apply, transpose_submatrix, submatrix_mul_equiv]
  rw [hr, hg]
  ext i j
  rw [reindex_apply, submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply]
  simp only [e.symm.apply_eq_iff_eq]
  split_ifs <;> simp only [smul_eq_mul, mul_one, mul_zero, t] <;> push_cast <;> ring

end main

end Hadamard256CW
