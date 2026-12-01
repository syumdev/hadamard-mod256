import Paley.PrimePower
import Hadamard128.Exact

/-! Bridge: L2's Paley theorems give `Hadamard128.HadamardExists` for prime `q`. -/

namespace Hadamard256

open Hadamard128

theorem hadI (q s : ℕ) (hq : q.Prime) (h3 : q % 4 = 3) (hs : q + 1 = s) : HadamardExists s := by
  have h := Paley.hadamard_paleyI_pp hq one_ne_zero (by simpa using h3)
  rw [pow_one, hs] at h
  exact h

theorem hadII (q s : ℕ) (hq : q.Prime) (h1 : q % 4 = 1) (hs : 2 * (q + 1) = s) : HadamardExists s := by
  have h := Paley.hadamard_paleyII_pp hq one_ne_zero (by simpa using h1)
  rw [pow_one, hs] at h
  exact h

end Hadamard256
