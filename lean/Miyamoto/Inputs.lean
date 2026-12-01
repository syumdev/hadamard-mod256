import Miyamoto.Theorem
import Miyamoto.BorderedExact
import Hadamard256.GSCheckSound
import Hadamard128.Tensor

/-!
# Exact Hadamard inputs for Miyamoto I

The recipes of the inputs are Paley I/II, Sylvester tensor powers `K(S(2^a), X)`, Goethals–Seidel
words (checked exactly by `checkGSN 0`, i.e. modulus `0`) and the four-row bordered GS array.
Modulus `0` means `ZMod 0 = ℤ`, so `MHExists 0 n` is an exact Hadamard matrix (`exact_of_mh0`).
-/

open Matrix

namespace Miyamoto

open Hadamard128

lemma exact_of_mh0 {n : ℕ} (h : MHExists 0 n) : Paley.HadamardExists n := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨hpm, hc⟩ := (isMH_iff_congr 0 H).mp hH
  refine ⟨H, hpm, ?_⟩
  ext i j
  have := hc i j
  simp only [Int.ModEq, Nat.cast_zero, Int.emod_zero, Fintype.card_fin] at this
  rw [this]
  simp [Matrix.one_apply]

lemma mh0_of_exact {n : ℕ} (h : Paley.HadamardExists n) : MHExists 0 n := h.mh 0

/-- `K(S(2^a), X)`: Sylvester tensor power. -/
lemma exact_pow_two_mul {n : ℕ} (h : Paley.HadamardExists n) (a : ℕ) :
    Paley.HadamardExists (2 ^ a * n) :=
  exact_of_mh0 (mhExists_pow_two_mul (mh0_of_exact h) a)

/-- Goethals–Seidel words checked at modulus `0`. -/
lemma exact_of_gs {n : ℕ} (W : GSCheck.Groups) (h : GSCheck.checkGSN 0 n W = true) :
    Paley.HadamardExists n :=
  exact_of_mh0 (Hadamard256.checkGSN_sound 0 n W h)

/-- Bordered GS words (exact hypotheses) over `ZMod m`. -/
lemma exact_of_bordered {m : ℕ} [NeZero m] (w : Fin 4 → ZMod m → ℤ)
    (hw : ∀ k z, w k z = 1 ∨ w k z = -1)
    (hcorr : ∀ u : ZMod m, u ≠ 0 → Hadamard256.corrW w u = -4)
    (hsum : ∀ k, ∑ z, w k z = if k = 0 then 2 else 0) :
    Paley.HadamardExists (4 * m + 4) := by
  obtain ⟨hpm, hg⟩ := Hadamard256.bordered_exact w hw hcorr hsum
  have := Paley.hadamardExists_of _ hpm hg
  simpa [Fintype.card_sum, Fintype.card_prod, ZMod.card, add_comm, mul_comm] using this

end Miyamoto
