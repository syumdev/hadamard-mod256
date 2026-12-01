import Hadamard128.Basic

/-!
# Exact Hadamard matrices

`HadamardExists` and `HadamardExists.mh`, copied verbatim from `../lean/Hadamard128/Main.lean`
(same namespace, same statements).  This module replaces `import Hadamard128.Main` in the
Track L3 files so that the M128 certificate modules (and their `native_decide` axioms) are not
imported into the M256 development.
-/

open Matrix

namespace Hadamard128

/-- An exact Hadamard matrix of order `n`. -/
def HadamardExists (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, IsPM H ∧ H * Hᵀ = (n : ℤ) • 1

theorem HadamardExists.mh {n : ℕ} (h : HadamardExists n) (M : ℕ) : MHExists M n := by
  obtain ⟨H, hpm, hH⟩ := h
  exact ⟨H, IsMH.of_exact M hpm (by simpa using hH)⟩

end Hadamard128
