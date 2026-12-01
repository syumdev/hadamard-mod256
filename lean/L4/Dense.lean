import L4.Sound
import L4Check

/-!
# Soundness of the explicit-matrix checker `L4Check.checkHad`

`Hdense B n` is the `±1` matrix decoded from hex-packed bits; `checkHad_sound` shows that
`checkHad 256 n B = true` makes it an `MH_256(n)`.
-/

open Matrix Finset

namespace Hadamard256.L4

open Hadamard128 L4Check GSCheck

/-- The decoded matrix. -/
def Hdense (B : ByteArray) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := of fun i j => ent B n i.val j.val

lemma ent_pm (B : ByteArray) (n i j : ℕ) : ent B n i j = 1 ∨ ent B n i j = -1 := by
  unfold ent; split <;> simp

lemma ent_sq (B : ByteArray) (n i j : ℕ) : ent B n i j * ent B n i j = 1 := by
  rcases ent_pm B n i j with h | h <;> rw [h] <;> norm_num

lemma rowsOf_get (B : ByteArray) (n i k : ℕ) (hi : i < n) (hk : k < n) :
    ((rowsOf B n)[i]!)[k]! = ent B n i k := by
  simp [rowsOf, hi, hk, getElem!_pos, Array.getElem_ofFn]

lemma dotAux_eq (a b : Array ℤ) (k : ℕ) (acc : ℤ) :
    dotAux a b k acc = acc + ∑ x ∈ range k, a[x]! * b[x]! := by
  induction k generalizing acc with
  | zero => simp [dotAux]
  | succ k ih => rw [dotAux, ih, sum_range_succ]; ring

lemma dotF_eq (R : Array (Array ℤ)) (n i j : ℕ) : dotF R n i j = dotR R n i j := by
  rw [dotF, dotAux_eq, dotR, sumTo_eq, zero_add]

lemma dotR_eq (B : ByteArray) (n : ℕ) (i j : Fin n) :
    dotR (rowsOf B n) n i.val j.val = (Hdense B n * (Hdense B n)ᵀ) i j := by
  rw [dotR, sumTo_eq, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [rowsOf_get B n _ _ i.isLt k.isLt, rowsOf_get B n _ _ j.isLt k.isLt]
  rfl

theorem checkHad_isMH (n : ℕ) (B : ByteArray) (h : checkHad 256 n B = true) :
    IsMH 256 (Hdense B n) := by
  rw [isMH_iff_congr]
  refine ⟨fun i j => ent_pm B n _ _, fun i j => ?_⟩
  rw [checkHad, checkHadR, allTo_iff] at h
  have off : ∀ a b : Fin n, a.val < b.val → (Hdense B n * (Hdense B n)ᵀ) a b ≡ 0 [ZMOD 256] := by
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

theorem checkHad_sound (n : ℕ) (B : ByteArray) (h : checkHad 256 n B = true) : MHExists 256 n := by
  have := mhExists_of_isMH (checkHad_isMH n B h)
  rwa [Fintype.card_fin] at this

end Hadamard256.L4
