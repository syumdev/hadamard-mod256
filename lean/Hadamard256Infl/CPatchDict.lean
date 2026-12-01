import Hadamard256Infl.CPatch

/-!
# Dictionary form of a group-circulant patch, with a memoised local check

Every block word is `±` one of `m` dictionary words: `k i j z = c i j * ws (σ i j) z`.  By
bilinearity, `∑_l xcorr (k i l) (k j l) u = ∑_l c i l c j l · xcorr (ws (σ i l)) (ws (σ j l)) u`,
so the local shift conditions need only the `m²` dictionary cross-correlations at each shift.
`checkU` computes them once per shift (`tabU`, an `Array.ofFn`) and `hloc_of_check` proves the
local hypothesis of `cpatch_step` from `∀ u, checkU … u = true`.
-/

open Matrix

namespace Hadamard256

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m t : ℕ}

/-- Block words from a dictionary. -/
def dk (ws : Fin m → G → ℤ) (c : Fin t → Fin t → ℤ) (σ : Fin t → Fin t → Fin m)
    (i j : Fin t) (z : G) : ℤ := c i j * ws (σ i j) z

lemma xcorr_smul (v w : G → ℤ) (a b : ℤ) (u : G) :
    xcorr (fun z => a * v z) (fun z => b * w z) u = a * b * xcorr v w u := by
  simp only [xcorr, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; ring

lemma div_lt_of_lt_sq {a m : ℕ} (h : a < m * m) : a / m < m := Nat.div_lt_of_lt_mul h
lemma mod_lt_of_lt_sq {a m : ℕ} (h : a < m * m) : a % m < m :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))

/-- All `m²` dictionary cross-correlations at the shift `u`. -/
def tabU (ws : Fin m → G → ℤ) (u : G) : Array ℤ :=
  Array.ofFn (n := m * m) fun ab =>
    xcorr (ws ⟨ab.val / m, div_lt_of_lt_sq ab.isLt⟩) (ws ⟨ab.val % m, mod_lt_of_lt_sq ab.isLt⟩) u

lemma tabU_get (ws : Fin m → G → ℤ) (u : G) (a b : Fin m) :
    (tabU ws u).getD (a.val * m + b.val) 0 = xcorr (ws a) (ws b) u := by
  have hlt : a.val * m + b.val < m * m := by
    have := a.isLt; have := b.isLt
    calc a.val * m + b.val < a.val * m + m := by omega
      _ = (a.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right _ (by omega)
  have hm : 0 < m := by have := b.isLt; omega
  have hd : (a.val * m + b.val) / m = a.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt b.isLt, zero_add]
  have hr : (a.val * m + b.val) % m = b.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  unfold tabU
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hlt, dite_true, Option.getD_some]
  congr 2 <;> apply Fin.ext <;> simp [hd, hr]

/-- The memoised local check at one shift. -/
def checkU (ws : Fin m → G → ℤ) (c : Fin t → Fin t → ℤ) (σ : Fin t → Fin t → Fin m)
    (A : Matrix (Fin t) (Fin t) ℤ) (s : ℕ) (u : G) : Bool :=
  let tb := tabU ws u
  (List.finRange t).all fun i => (List.finRange t).all fun j =>
    decide ((((∑ l, c i l * c j l * tb.getD ((σ i l).val * m + (σ j l).val) 0 : ℤ)) : ZMod 256) =
      ((A * Aᵀ) i j : ZMod 256) - (if i = j then (s : ZMod 256) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 256) else 0))

theorem hloc_of_check (ws : Fin m → G → ℤ) (c : Fin t → Fin t → ℤ) (σ : Fin t → Fin t → Fin m)
    (A : Matrix (Fin t) (Fin t) ℤ) (s : ℕ) (h : ∀ u, checkU ws c σ A s u = true) :
    ∀ i j u, ((∑ l, xcorr (dk ws c σ i l) (dk ws c σ j l) u : ℤ) : ZMod 256) =
      ((A * Aᵀ) i j : ZMod 256) - (if i = j then (s : ZMod 256) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 256) else 0) := by
  intro i j u
  have hu := h u
  simp only [checkU, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hu
  have := hu i j
  rw [← this]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tabU_get]
  have : dk ws c σ i l = fun z => c i l * ws (σ i l) z := rfl
  have h2 : dk ws c σ j l = fun z => c j l * ws (σ j l) z := rfl
  rw [this, h2, xcorr_smul]

end Hadamard256
