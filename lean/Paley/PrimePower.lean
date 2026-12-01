import Paley.Construction
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Paley I / II for every odd prime power `q = p ^ k`, via `GaloisField p k`
-/

namespace Paley

open Hadamard128 (MHExists)

theorem hadamard_paleyI_pp {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (h3 : p ^ k % 4 = 3) :
    HadamardExists (p ^ k + 1) := by
  haveI := Fact.mk hp
  classical
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk]
  have := paleyI_hadamard (F := GaloisField p k) (by rw [hc]; exact h3)
  rwa [hc] at this

theorem hadamard_paleyII_pp {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (h1 : p ^ k % 4 = 1) :
    HadamardExists (2 * (p ^ k + 1)) := by
  haveI := Fact.mk hp
  classical
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk]
  have := paleyII_hadamard (F := GaloisField p k) (by rw [hc]; exact h1)
  rwa [hc] at this

/-- Paley I instance: `n = p ^ k + 1` with `p ^ k ≡ 3 (mod 4)`. -/
theorem mh_of_paleyI {n p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (h3 : p ^ k % 4 = 3)
    (hn : p ^ k + 1 = n) (M : ℕ) : MHExists M n :=
  hn ▸ (hadamard_paleyI_pp hp hk h3).mh M

/-- Paley II instance: `n = 2 (p ^ k + 1)` with `p ^ k ≡ 1 (mod 4)`. -/
theorem mh_of_paleyII {n p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (h1 : p ^ k % 4 = 1)
    (hn : 2 * (p ^ k + 1) = n) (M : ℕ) : MHExists M n :=
  hn ▸ (hadamard_paleyII_pp hp hk h1).mh M

end Paley
