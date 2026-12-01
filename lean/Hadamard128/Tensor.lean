import Hadamard128.Normalize

/-!
# Lemma C: tensor doubling

`H ⊗ S` with `H` an `MH_M(n)` and `S` an exact Hadamard matrix of order `k` is an `MH_M(nk)`.
We only need `S = H_2 = [[1,1],[1,-1]]`, iterated (equivalently a Sylvester matrix).
-/

open Matrix
open scoped Kronecker

namespace Hadamard128

theorem IsMH.kronecker {M : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix ι ι ℤ} (hH : IsMH M H) {S : Matrix κ κ ℤ} (hSpm : IsPM S)
    (hS : S * Sᵀ = (Fintype.card κ : ℤ) • 1) : IsMH M (H ⊗ₖ S) := by
  refine ⟨fun ⟨i, k⟩ ⟨j, l⟩ => ?_, ?_⟩
  · simp only [kroneckerMap_apply]
    rcases hH.pm i j with h1 | h1 <;> rcases hSpm k l with h2 | h2 <;> simp [h1, h2]
  · have hmap : modM M (H ⊗ₖ S) = modM M H ⊗ₖ modM M S := by
      ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]
    have hS' : modM M S * (modM M S)ᵀ = (Fintype.card κ : ZMod M) • 1 := by
      rw [← modM_transpose, ← modM_mul, hS, modM_smul_one]; push_cast; rfl
    rw [hmap, ← kroneckerMap_transpose, ← mul_kronecker_mul, hH.gram, hS', smul_kronecker,
      kronecker_smul, one_kronecker_one, smul_smul, Fintype.card_prod]
    push_cast; ring_nf

theorem mhExists_double {M n : ℕ} (h : MHExists M n) : MHExists M (2 * n) := by
  obtain ⟨H, hH⟩ := h
  have h2 : Hd 2 * (Hd 2)ᵀ = (Fintype.card (Fin 2) : ℤ) • 1 := by
    rw [Fintype.card_fin]; exact Hd_gram (Or.inr rfl)
  have hpm : IsPM (Hd 2) := by intro a c; fin_cases a <;> fin_cases c <;> simp [Hd]
  have := mhExists_of_isMH (hH.kronecker hpm h2)
  simpa [Fintype.card_prod, mul_comm] using this

/-- **Lemma C**: `MH_M(n)` gives `MH_M(2^s n)`. -/
theorem mhExists_pow_two_mul {M n : ℕ} (h : MHExists M n) (s : ℕ) : MHExists M (2 ^ s * n) := by
  induction s with
  | zero => simpa using h
  | succ s ih => rw [pow_succ, mul_comm (2 ^ s) 2, mul_assoc]; exact mhExists_double ih

end Hadamard128
