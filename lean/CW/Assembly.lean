import CW.Turyn

/-!
# Assembly: T-sequence data + Turyn or explicit Williamson-type data ⇒ `HadamardExists`

Per-order files supply compact data (strings of `+`, `-`, `0`) and decide the finite checks
with `native_decide`; the theorems here turn those checks into an exact Hadamard matrix.
-/

open Matrix

namespace Hadamard256CW
open Hadamard128

set_option linter.unusedSectionVars false

/-- `+ ↦ 1`, `- ↦ -1`, anything else `↦ 0`. -/
def parseSgn (c : Char) : ℤ := if c = '+' then 1 else if c = '-' then -1 else 0

def parseArr (s : String) : Array ℤ := (s.toList.map parseSgn).toArray

section tseq
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The combined periodic autocorrelation of the T-sequences gives `∑ C Cᵀ = |G| I`. -/
lemma T_of_corr (x : Fin 4 → G → ℤ)
    (h : ∀ u : G, ∑ r : Fin 4, xcorr (x r) (x r) u = if u = 0 then (Fintype.card G : ℤ) else 0) :
    circulant (x 0) * (circulant (x 0))ᵀ + circulant (x 1) * (circulant (x 1))ᵀ +
      circulant (x 2) * (circulant (x 2))ᵀ + circulant (x 3) * (circulant (x 3))ᵀ
      = (Fintype.card G : ℤ) • 1 := by
  ext i j
  have := h (i - j)
  rw [Fin.sum_univ_four] at this
  simp only [Matrix.add_apply, circ_mul_circT_apply, Matrix.smul_apply, Matrix.one_apply, this,
    sub_eq_zero, smul_eq_mul]
  split_ifs <;> simp

/-- Cooper–Wallis with a Turyn-type quadruple. -/
theorem cw_turyn (x : Fin 4 → G → ℤ)
    (hT : ∀ u : G, ∑ r : Fin 4, xcorr (x r) (x r) u = if u = 0 then (Fintype.card G : ℤ) else 0)
    (hE : ∀ u v, OneHot (E0 (fun r => circulant (x r)) u v) (E1 (fun r => circulant (x r)) u v)
      (E2 (fun r => circulant (x r)) u v) (E3 (fun r => circulant (x r)) u v))
    {w : ℕ} (hw : 0 < w) {e : ℕ → ℤ} (h : TurynOK w e) :
    HadamardExists (4 * Fintype.card G * w) := by
  obtain ⟨p0, p1, p2, a01, a02, a03, a12, a13, _, hW⟩ := turyn_W h hw
  have := cw_hadamard (fun r => circulant (x r)) (fun r => isCirc_circ _) (T_of_corr x hT) hE
    (1 + Xb w e) (1 - Xb w e) (Yb w e) (Yb w e) p0 p1 p2 p2 a01 a02 a03 a12 a13 rfl
    (by simpa [Fintype.card_fin] using hW)
  simpa [Fintype.card_fin] using this

/-- Cooper–Wallis with four explicit amicable ±1 matrices (checked entrywise). -/
theorem cw_explicit (x : Fin 4 → G → ℤ)
    (hT : ∀ u : G, ∑ r : Fin 4, xcorr (x r) (x r) u = if u = 0 then (Fintype.card G : ℤ) else 0)
    (hE : ∀ u v, OneHot (E0 (fun r => circulant (x r)) u v) (E1 (fun r => circulant (x r)) u v)
      (E2 (fun r => circulant (x r)) u v) (E3 (fun r => circulant (x r)) u v))
    {w : ℕ} (W : Fin 4 → Fin w → Fin w → ℤ)
    (hpm : ∀ k i j, W k i j = 1 ∨ W k i j = -1)
    (hamic : ∀ k l : Fin 4, k < l → ∀ i j, ∑ c, W l i c * W k j c = ∑ c, W k i c * W l j c)
    (hsum : ∀ i j, ∑ k : Fin 4, ∑ c, W k i c * W k j c = if i = j then 4 * (w : ℤ) else 0) :
    HadamardExists (4 * Fintype.card G * w) := by
  let M : Fin 4 → Matrix (Fin w) (Fin w) ℤ := fun k => Matrix.of (W k)
  have am : ∀ k l : Fin 4, k < l → M l * (M k)ᵀ = M k * (M l)ᵀ := by
    intro k l hkl; ext i j; simpa [M, Matrix.mul_apply] using hamic k l hkl i j
  have hs : M 0 * (M 0)ᵀ + M 1 * (M 1)ᵀ + M 2 * (M 2)ᵀ + M 3 * (M 3)ᵀ
      = (4 * (Fintype.card (Fin w) : ℤ)) • 1 := by
    ext i j
    have := hsum i j
    rw [Fin.sum_univ_four] at this
    simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, M, of_apply, this,
      Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> simp
  have := cw_hadamard (fun r => circulant (x r)) (fun r => isCirc_circ _) (T_of_corr x hT) hE
    (M 0) (M 1) (M 2) (M 3) (fun i j => hpm 0 i j) (fun i j => hpm 1 i j) (fun i j => hpm 2 i j)
    (fun i j => hpm 3 i j) (am 0 1 (by decide)) (am 0 2 (by decide)) (am 0 3 (by decide))
    (am 1 2 (by decide)) (am 1 3 (by decide)) (am 2 3 (by decide)) hs
  simpa [Fintype.card_fin] using this

end tseq

end Hadamard256CW
