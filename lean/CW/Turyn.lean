import CW.Theorem

/-!
# Turyn-type Williamson-type matrices from a negacyclic sequence

Data: `w` and a function `e : ℕ → ℤ` (only `e 0, …, e (2w-1)` matter).  With `m = w + w`,
`N = 2m` and the negacyclic extension `et d = e d` (`d < m`), `et d = -e (d - m)` (`d ≥ m`),
define the `m × m` matrix `Cm i j = (-1)^i · et (j - i)`.  The finite check `TurynOK`
(symmetry, entry pattern, negacyclicity, the negacyclic autocorrelation, and the block form
`[[X, Y], [Y, -X]]`) implies that `Cm` is a symmetric conference matrix with `Cm Cmᵀ = (m-1) I`
(`Cm_gram`, via a half-period shift lemma — no `m³` computation), and hence that
`(1 + X, 1 - X, Y, Y)` satisfy the Williamson-type hypotheses of `cw_hadamard` (`turyn_W`).
This is the construction used for the Paley conference matrix on `PG(1,q)`; no finite-field
theory is needed because the sequence itself is checked.
-/

open Matrix

namespace Hadamard256CW
open Hadamard128

set_option linter.unusedSectionVars false

section shift
variable {N : ℕ} [NeZero N]

lemma sum_shift_nat (m : ℕ) (g : ZMod N → ℤ) (hg : ∀ x, g (x + m) = g x) (n : ℕ) :
    ∑ k ∈ Finset.range m, g ((k : ZMod N) + n) = ∑ k ∈ Finset.range m, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ' (fun k : ℕ => g ((k : ZMod N) + n)) m
    have h2 := Finset.sum_range_succ (fun k : ℕ => g ((k : ZMod N) + n)) m
    have e : ∀ k : ℕ, g (((k + 1 : ℕ) : ZMod N) + n) = g ((k : ZMod N) + ((n + 1 : ℕ) : ZMod N)) := by
      intro k; congr 1; push_cast; ring
    have hm : g ((m : ZMod N) + n) = g (((0 : ℕ) : ZMod N) + n) := by
      rw [Nat.cast_zero, zero_add, add_comm]; exact hg _
    simp only [e] at h1
    linarith

lemma sum_shift (m : ℕ) (g : ZMod N → ℤ) (hg : ∀ x, g (x + m) = g x) (c : ZMod N) :
    ∑ k ∈ Finset.range m, g ((k : ZMod N) + c) = ∑ k ∈ Finset.range m, g k := by
  have := sum_shift_nat m g hg c.val
  rwa [ZMod.natCast_zmod_val] at this

end shift

/-- Negacyclic extension of `e` to `ZMod (2m)`. -/
def et (m : ℕ) (e : ℕ → ℤ) (d : ZMod (2 * m)) : ℤ := if d.val < m then e d.val else -e (d.val - m)

def sgn (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

lemma sgn_mul_self (i : ℕ) : sgn i * sgn i = 1 := by unfold sgn; split_ifs <;> norm_num

/-- `Cf i j = (-1)^i et (j - i)` (a plain function, so that its finite checks are decidable). -/
def Cf (m : ℕ) (e : ℕ → ℤ) (i j : Fin m) : ℤ :=
  sgn i * et m e (((j : ℕ) : ZMod (2 * m)) - ((i : ℕ) : ZMod (2 * m)))

/-- The matrix with entries `Cf`. -/
def Cm (m : ℕ) (e : ℕ → ℤ) : Matrix (Fin m) (Fin m) ℤ := Matrix.of (Cf m e)

@[simp] lemma Cm_apply (m : ℕ) (e : ℕ → ℤ) (i j : Fin m) : Cm m e i j = Cf m e i j := rfl

/-- Negacyclic autocorrelation. -/
def ncorr (m : ℕ) (e : ℕ → ℤ) (u : ZMod (2 * m)) : ℤ :=
  ∑ k : Fin m, et m e ((k : ℕ) : ZMod (2 * m)) * et m e (((k : ℕ) : ZMod (2 * m)) + u)

/-- The finite certificate for a Turyn-type quadruple of order `w`. -/
def TurynOK (w : ℕ) (e : ℕ → ℤ) : Prop :=
  (∀ i j : Fin (w + w), Cf (w + w) e i j = Cf (w + w) e j i) ∧
  (∀ i j : Fin (w + w), if i = j then Cf (w + w) e i j = 0
      else (Cf (w + w) e i j = 1 ∨ Cf (w + w) e i j = -1)) ∧
  (∀ x : Fin (2 * (w + w)), et (w + w) e (((x : ℕ) : ZMod (2 * (w + w))) + ((w + w : ℕ) : ZMod (2 * (w + w)))) =
      -et (w + w) e ((x : ℕ) : ZMod (2 * (w + w)))) ∧
  (∀ d : Fin (w + w), ncorr (w + w) e ((d : ℕ) : ZMod (2 * (w + w))) =
      if (d : ℕ) = 0 then ((w + w : ℕ) : ℤ) - 1 else 0) ∧
  (∀ d : Fin (w + w), ncorr (w + w) e (-((d : ℕ) : ZMod (2 * (w + w)))) =
      if (d : ℕ) = 0 then ((w + w : ℕ) : ℤ) - 1 else 0) ∧
  (∀ i j : Fin w, Cf (w + w) e (Fin.natAdd w i) (Fin.natAdd w j) = -Cf (w + w) e (Fin.castAdd w i) (Fin.castAdd w j) ∧
      Cf (w + w) e (Fin.natAdd w i) (Fin.castAdd w j) = Cf (w + w) e (Fin.castAdd w i) (Fin.natAdd w j))



instance (w : ℕ) (e : ℕ → ℤ) : Decidable (TurynOK w e) := by unfold TurynOK; infer_instance

section gram
variable {m : ℕ} [NeZero m] {e : ℕ → ℤ}

lemma neg_of_fin (h : ∀ x : Fin (2 * m), et m e (((x : ℕ) : ZMod (2 * m)) + (m : ZMod (2 * m))) =
      -et m e ((x : ℕ) : ZMod (2 * m))) (x : ZMod (2 * m)) :
    et m e (x + (m : ZMod (2 * m))) = -et m e x := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have := h ⟨x.val, ZMod.val_lt x⟩
  simpa only [ZMod.natCast_zmod_val] using this

lemma ncorr_of_diff (hneg : ∀ x : ZMod (2 * m), et m e (x + (m : ZMod (2 * m))) = -et m e x)
    (i j : Fin m) :
    ∑ k : Fin m, et m e (((k : ℕ) : ZMod (2 * m)) - ((i : ℕ) : ZMod (2 * m))) *
        et m e (((k : ℕ) : ZMod (2 * m)) - ((j : ℕ) : ZMod (2 * m)))
      = ncorr m e (((i : ℕ) : ZMod (2 * m)) - ((j : ℕ) : ZMod (2 * m))) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  set g : ZMod (2 * m) → ℤ := fun x => et m e (x - ((i : ℕ) : ZMod (2 * m))) *
    et m e (x - ((j : ℕ) : ZMod (2 * m))) with hgdef
  have hg : ∀ x, g (x + m) = g x := by
    intro x
    simp only [hgdef]
    have h1 : x + (m : ZMod (2 * m)) - ((i : ℕ) : ZMod (2 * m)) = (x - (i : ℕ)) + m := by ring
    have h2 : x + (m : ZMod (2 * m)) - ((j : ℕ) : ZMod (2 * m)) = (x - (j : ℕ)) + m := by ring
    rw [h1, h2, hneg, hneg, neg_mul_neg]
  have hs := sum_shift m g hg ((i : ℕ) : ZMod (2 * m))
  rw [Fin.sum_univ_eq_sum_range (fun k => g (k : ZMod (2 * m))) m]
  rw [← hs, ncorr, Fin.sum_univ_eq_sum_range
    (fun k => et m e (k : ZMod (2 * m)) * et m e ((k : ZMod (2 * m)) + ((i : ℕ) - (j : ℕ) : ZMod (2 * m)))) m]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [hgdef]
  congr 2 <;> ring

lemma Cm_gram (hneg : ∀ x : ZMod (2 * m), et m e (x + (m : ZMod (2 * m))) = -et m e x)
    (hpos : ∀ d : Fin m, ncorr m e ((d : ℕ) : ZMod (2 * m)) = if (d : ℕ) = 0 then (m : ℤ) - 1 else 0)
    (hnegc : ∀ d : Fin m, ncorr m e (-((d : ℕ) : ZMod (2 * m))) = if (d : ℕ) = 0 then (m : ℤ) - 1 else 0) :
    Cm m e * (Cm m e)ᵀ = ((m : ℤ) - 1) • 1 := by
  ext i j
  have hsum : (Cm m e * (Cm m e)ᵀ) i j = sgn i * sgn j *
      ∑ k : Fin m, et m e (((k : ℕ) : ZMod (2 * m)) - ((i : ℕ) : ZMod (2 * m))) *
        et m e (((k : ℕ) : ZMod (2 * m)) - ((j : ℕ) : ZMod (2 * m))) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Cm_apply, Cf, transpose_apply]; ring
  rw [hsum, ncorr_of_diff hneg, Matrix.smul_apply, Matrix.one_apply]
  rcases le_or_gt (j : ℕ) (i : ℕ) with hji | hij
  · have hd : ((i : ℕ) : ZMod (2 * m)) - ((j : ℕ) : ZMod (2 * m)) = (((i : ℕ) - (j : ℕ) : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_sub hji]
    have hlt : (i : ℕ) - (j : ℕ) < m := by omega
    have := hpos ⟨(i : ℕ) - (j : ℕ), hlt⟩
    simp only at this
    rw [hd, this]
    by_cases h : i = j
    · subst h; simp [sgn_mul_self]
    · have h' : (i : ℕ) - (j : ℕ) ≠ 0 := by
        intro h0; apply h; ext; omega
      simp [h, h']
  · have hd : ((i : ℕ) : ZMod (2 * m)) - ((j : ℕ) : ZMod (2 * m)) = -((((j : ℕ) - (i : ℕ) : ℕ) : ZMod (2 * m))) := by
      rw [Nat.cast_sub hij.le]; ring
    have hlt : (j : ℕ) - (i : ℕ) < m := by omega
    have := hnegc ⟨(j : ℕ) - (i : ℕ), hlt⟩
    simp only at this
    rw [hd, this]
    have h : i ≠ j := by intro h; subst h; omega
    have h' : (j : ℕ) - (i : ℕ) ≠ 0 := by omega
    simp [h, h']

end gram

section blocks
variable {w : ℕ} {e : ℕ → ℤ}

/-- The `X` and `Y` blocks of `Cm = [[X, Y], [Y, -X]]`. -/
def Xb (w : ℕ) (e : ℕ → ℤ) : Matrix (Fin w) (Fin w) ℤ :=
  Matrix.of fun i j => Cf (w + w) e (Fin.castAdd w i) (Fin.castAdd w j)
def Yb (w : ℕ) (e : ℕ → ℤ) : Matrix (Fin w) (Fin w) ℤ :=
  Matrix.of fun i j => Cf (w + w) e (Fin.castAdd w i) (Fin.natAdd w j)

lemma lo_ne_hi (i j : Fin w) : Fin.castAdd w i ≠ Fin.natAdd w j := by
  intro hc; have := congrArg Fin.val hc; simp at this; omega

variable (h : TurynOK w e)
include h

lemma Xb_symm : (Xb w e)ᵀ = Xb w e := by
  ext i j; simp only [transpose_apply, Xb, of_apply]; exact h.1 _ _

lemma Yb_symm : (Yb w e)ᵀ = Yb w e := by
  ext i j; simp only [transpose_apply, Yb, of_apply]
  rw [h.1 (Fin.castAdd w j) (Fin.natAdd w i), (h.2.2.2.2.2 i j).2]



lemma Cm_gram_of (hw : 0 < w) : Cm (w + w) e * (Cm (w + w) e)ᵀ = (((w + w : ℕ) : ℤ) - 1) • 1 := by
  have : NeZero (w + w) := ⟨by omega⟩
  exact Cm_gram (neg_of_fin h.2.2.1) h.2.2.2.1 h.2.2.2.2.1

lemma XY_gram (hw : 0 < w) :
    Xb w e * (Xb w e)ᵀ + Yb w e * (Yb w e)ᵀ = (((w + w : ℕ) : ℤ) - 1) • 1 := by
  have hG := Cm_gram_of h hw
  ext i j
  have := congrFun (congrFun hG (Fin.castAdd w i)) (Fin.castAdd w j)
  rw [Matrix.mul_apply, Fin.sum_univ_add] at this
  simp only [transpose_apply, Cm_apply, Matrix.smul_apply, Matrix.one_apply, Fin.castAdd_inj] at this
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Xb, Yb, of_apply, Matrix.smul_apply,
    Matrix.one_apply]
  exact this

lemma XY_comm (hw : 0 < w) : Xb w e * (Yb w e)ᵀ = Yb w e * (Xb w e)ᵀ := by
  have hG := Cm_gram_of h hw
  ext i j
  have := congrFun (congrFun hG (Fin.castAdd w i)) (Fin.natAdd w j)
  rw [Matrix.mul_apply, Fin.sum_univ_add] at this
  simp only [transpose_apply, Cm_apply, Matrix.smul_apply, Matrix.one_apply,
    if_neg (lo_ne_hi i j), smul_zero] at this
  have hb1 : ∀ k : Fin w, Cf (w + w) e (Fin.natAdd w j) (Fin.castAdd w k) = Yb w e j k :=
    fun k => (h.2.2.2.2.2 j k).2
  have hb2 : ∀ k : Fin w, Cf (w + w) e (Fin.natAdd w j) (Fin.natAdd w k) = -Xb w e j k :=
    fun k => (h.2.2.2.2.2 j k).1
  simp only [hb1, hb2] at this
  simp only [Matrix.mul_apply, transpose_apply]
  have e1 : ∀ k : Fin w, Cf (w + w) e (Fin.castAdd w i) (Fin.castAdd w k) = Xb w e i k := fun _ => rfl
  have e2 : ∀ k : Fin w, Cf (w + w) e (Fin.castAdd w i) (Fin.natAdd w k) = Yb w e i k := fun _ => rfl
  simp only [e1, e2, mul_neg, Finset.sum_neg_distrib] at this
  have : ∑ k, Xb w e i k * Yb w e j k = ∑ k, Yb w e i k * Xb w e j k := by linarith
  exact this

lemma X_diag (i : Fin w) : Xb w e i i = 0 := by
  have := h.2.1 (Fin.castAdd w i) (Fin.castAdd w i); simpa [Xb] using this

lemma X_off {i j : Fin w} (hij : i ≠ j) : Xb w e i j = 1 ∨ Xb w e i j = -1 := by
  have := h.2.1 (Fin.castAdd w i) (Fin.castAdd w j)
  rw [if_neg (fun hc => hij (Fin.castAdd_inj.1 hc))] at this
  simpa [Xb] using this

lemma Y_pm (i j : Fin w) : Yb w e i j = 1 ∨ Yb w e i j = -1 := by
  have := h.2.1 (Fin.castAdd w i) (Fin.natAdd w j)
  rw [if_neg (lo_ne_hi i j)] at this
  simpa [Yb] using this

lemma pm_one_add : IsPM (1 + Xb w e) := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.add_apply, X_diag h]
  · rcases X_off h hij with hx | hx <;> simp [Matrix.add_apply, Matrix.one_apply_ne hij, hx]

lemma pm_one_sub : IsPM (1 - Xb w e) := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.sub_apply, X_diag h]
  · rcases X_off h hij with hx | hx <;> simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hx]

/-- The Turyn quadruple `(1 + X, 1 - X, Y, Y)` meets the hypotheses of `cw_hadamard`. -/
theorem turyn_W (hw : 0 < w) :
    let X := Xb w e; let Y := Yb w e
    IsPM (1 + X) ∧ IsPM (1 - X) ∧ IsPM Y ∧
    (1 - X) * (1 + X)ᵀ = (1 + X) * (1 - X)ᵀ ∧ Y * (1 + X)ᵀ = (1 + X) * Yᵀ ∧
    Y * (1 + X)ᵀ = (1 + X) * Yᵀ ∧ Y * (1 - X)ᵀ = (1 - X) * Yᵀ ∧ Y * (1 - X)ᵀ = (1 - X) * Yᵀ ∧
    Y * Yᵀ = Y * Yᵀ ∧
    (1 + X) * (1 + X)ᵀ + (1 - X) * (1 - X)ᵀ + Y * Yᵀ + Y * Yᵀ = (4 * (w : ℤ)) • 1 := by
  intro X Y
  have hXs : Xᵀ = X := Xb_symm h
  have hYs : Yᵀ = Y := Yb_symm h
  have hXY : X * Y = Y * X := by have := XY_comm h hw; rwa [hXs, hYs] at this
  have hG : X * Xᵀ + Y * Yᵀ = (((w + w : ℕ) : ℤ) - 1) • 1 := XY_gram h hw
  have a1 : (1 - X) * (1 + X)ᵀ = (1 + X) * (1 - X)ᵀ := by
    rw [transpose_add, transpose_sub, transpose_one, hXs]; noncomm_ring
  have a2 : Y * (1 + X)ᵀ = (1 + X) * Yᵀ := by
    rw [transpose_add, transpose_one, hXs, hYs, mul_add, add_mul, mul_one, one_mul, hXY]
  have a3 : Y * (1 - X)ᵀ = (1 - X) * Yᵀ := by
    rw [transpose_sub, transpose_one, hXs, hYs, mul_sub, sub_mul, mul_one, one_mul, hXY]
  refine ⟨pm_one_add h, pm_one_sub h, fun i j => Y_pm h i j, a1, a2, a2, a3, a3, rfl, ?_⟩
  have e1 : (1 + X) * (1 + X)ᵀ + (1 - X) * (1 - X)ᵀ + Y * Yᵀ + Y * Yᵀ
      = (2 : ℤ) • (1 : Matrix (Fin w) (Fin w) ℤ) + (2 : ℤ) • (X * Xᵀ + Y * Yᵀ) := by
    rw [transpose_add, transpose_sub, transpose_one]
    simp only [two_smul]; noncomm_ring
  rw [e1, hG, smul_smul, ← add_smul]
  congr 1; push_cast; ring

end blocks

end Hadamard256CW
