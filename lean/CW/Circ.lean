import Hadamard128.Basic

/-!
# Group-developed (circulant) matrices over an arbitrary finite abelian group

`circulant v x y = v (x - y)` (Mathlib).  `rev` is the reversal permutation `x ↦ -x`.
These are the facts needed to apply the Goethals–Seidel array to group-developed blocks
over any finite additive commutative group `G` (e.g. `ZMod a × (ZMod 3)³`).
-/

open Matrix

namespace Hadamard256CW

variable {α : Type*} [CommRing α]
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The reversal permutation matrix `x ↦ -x`. -/
def rev (α G : Type*) [CommRing α] [AddCommGroup G] [DecidableEq G] : Matrix G G α :=
  of fun x y => if y = -x then 1 else 0

lemma rev_transpose : (rev α G)ᵀ = rev α G := by
  ext x y
  simp only [rev, transpose_apply, of_apply]
  by_cases h : y = -x
  · subst h; simp
  · have : ¬ x = -y := by intro h'; apply h; rw [h', neg_neg]
    simp [h, this]

lemma rev_mul_apply (M : Matrix G G α) (x y : G) : (rev α G * M) x y = M (-x) y := by
  simp [rev, Matrix.mul_apply]

lemma mul_rev_apply (M : Matrix G G α) (x y : G) : (M * rev α G) x y = M x (-y) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (-y)]
  · simp [rev]
  · intro z _ hz
    have : ¬ y = -z := by intro h; apply hz; rw [h, neg_neg]
    simp [rev, this]
  · simp

lemma rev_mul_rev : rev α G * rev α G = 1 := by
  refine Matrix.ext fun x y => ?_
  rw [rev_mul_apply, Matrix.one_apply]
  simp only [rev, of_apply, neg_neg]
  by_cases h : y = x
  · simp [h]
  · simp [h, Ne.symm h]

lemma circ_mul_rev (v : G → α) : circulant v * rev α G = rev α G * (circulant v)ᵀ := by
  ext x y
  rw [mul_rev_apply, rev_mul_apply, transpose_apply, circulant_apply, circulant_apply]
  congr 1; abel

lemma circ_transpose (v : G → α) : (circulant v)ᵀ = circulant (fun z => v (-z)) := by
  ext x y; simp [circulant_apply, neg_sub]

lemma circ_comm (v w : G → α) : circulant v * circulant w = circulant w * circulant v :=
  circulant_mul_comm v w

/-- The product `circ v * (circ w)ᵀ` is the cross-correlation at `x - y`. -/
def xcorr (v w : G → α) (u : G) : α := ∑ z, v (u + z) * w z

lemma circ_mul_circT_apply (v w : G → α) (x y : G) :
    (circulant v * (circulant w)ᵀ) x y = xcorr v w (x - y) := by
  rw [Matrix.mul_apply, xcorr]
  simp only [transpose_apply, circulant_apply]
  exact Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun z => by
    simp only [Equiv.subLeft_apply]; congr 2 <;> abel_nf)

/-- Row sums of the blocks that occur in a GS array of circulants. -/
lemma rowsum_circ (v : G → α) (x : G) : ∑ y, circulant v x y = ∑ z, v z :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)

lemma rowsum_mul_rev (M : Matrix G G α) (x : G) : ∑ y, (M * rev α G) x y = ∑ y, M x y := by
  simp only [mul_rev_apply]
  exact Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)

lemma rowsum_circT (v : G → α) (x : G) : ∑ y, (circulant v)ᵀ x y = ∑ z, v z := by
  simp only [transpose_apply, circulant_apply]
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)

end Hadamard256CW
