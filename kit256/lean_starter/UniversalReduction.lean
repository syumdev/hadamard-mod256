import Mathlib

/-
  UNCOMPILED STARTER: integrate these definitions and arithmetic lemmas with the
  existing M128 Lean project. No claim that this file has been built here.
  The final M256 theorem additionally needs the matrix composition theorem and
  concrete proofs of the finite base and coupling facts.
-/
namespace M256Verification
open scoped BigOperators

def SignMatrix (n : ℕ) := Fin n → Fin n → ℤ

def IsBinary {n : ℕ} (H : SignMatrix n) : Prop :=
  ∀ i j, H i j = 1 ∨ H i j = -1

def MH (M n : ℕ) : Prop :=
  ∃ H : SignMatrix n, IsBinary H ∧
    ∀ i j : Fin n, i ≠ j → (M : ℤ) ∣ ∑ k : Fin n, H i k * H j k

def IsExact {n : ℕ} (H : SignMatrix n) : Prop :=
  IsBinary H ∧ ∀ i j : Fin n, i ≠ j → (∑ k : Fin n, H i k * H j k) = 0

theorem exact_implies_modular (M n : ℕ) (H : SignMatrix n)
    (h : IsExact H) : MH M n := by
  refine ⟨H, h.1, ?_⟩
  intro i j hij
  rw [h.2 i j hij]
  exact dvd_zero _

theorem residue_induction_index (P : ℕ → Prop) (h : ℕ) (hpos : 0 < h)
    (base : ∀ j, j < h → P j)
    (step : ∀ j, P j → P (j + h)) : ∀ j, P j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < h
    · exact base j hj
    · have hle : h ≤ j := by omega
      have hsmall : j - h < j := by omega
      have hs : P (j - h + h) := step (j - h) (ih (j - h) hsmall)
      simpa only [Nat.sub_add_cancel hle] using hs

theorem residue_induction (P : ℕ → Prop) (a h : ℕ) (hpos : 0 < h)
    (base : ∀ j, j < h → P (a + 256 * j))
    (step : ∀ j, P (a + 256 * j) → P (a + 256 * (j + h))) :
    ∀ j, P (a + 256 * j) :=
  residue_induction_index (fun j => P (a + 256 * j)) h hpos base step

theorem universal_from_odd_residues (P : ℕ → Prop)
    (oddResidues : ∀ a, a < 256 → a % 8 = 4 → ∀ j, P (a + 256*j))
    (double : ∀ n, P n → P (2*n)) : ∀ L : ℕ, 0 < L → P (4*L) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL
    by_cases he : L % 2 = 0
    · have hpos : 0 < L / 2 := by omega
      have hsmall : L / 2 < L := by omega
      have hs := double (4*(L/2)) (ih (L/2) hsmall hpos)
      have heq : 2*(4*(L/2)) = 4*L := by omega
      exact heq ▸ hs
    · let a := (4*L) % 256
      let j := (4*L) / 256
      have ha : a < 256 := by dsimp [a]; omega
      have ha8 : a % 8 = 4 := by dsimp [a]; omega
      have heq : a + 256*j = 4*L := by dsimp [a,j]; omega
      exact heq ▸ oddResidues a ha ha8 j

end M256Verification
