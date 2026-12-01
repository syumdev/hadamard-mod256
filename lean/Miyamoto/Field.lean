import Miyamoto.Abstract
import Paley.Construction

/-!
# Miyamoto I over a finite field

For a finite field `F` with `q = |F| ≡ 1 (mod 4)` and an exact Hadamard matrix of order `q - 1`,
`miyamoto_hadamard` gives an exact Hadamard matrix of order `4q` (Miyamoto 1991).

The conference blocks come from `Q x y = χ (x - y)` restricted to the nonzero squares `S` and
nonsquares `N` (each of size `m = (q-1)/2`): `C1 = -Q|S×S`, `C2 = Q|S×N`, `C4 = Q|N×N`.
-/

open Matrix Finset

namespace Miyamoto

open Paley (χ)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Square / nonsquare bookkeeping -/

lemma chi_cases (x : F) : χ F x = 0 ∨ χ F x = 1 ∨ χ F x = -1 := by
  by_cases hx : x = 0
  · subst hx; left; exact Paley.chi_zero
  · right; exact Paley.chi_pm hx

lemma chi_eq_zero_iff (x : F) : χ F x = 0 ↔ x = 0 := by
  constructor
  · intro h; by_contra hx; rcases Paley.chi_pm hx with h' | h' <;> rw [h'] at h <;> norm_num at h
  · rintro rfl; exact Paley.chi_zero

/-- `f y = [y = 0] f y + [χ y = 1] f y + [χ y = -1] f y`. -/
lemma split_sum (f : F → ℤ) :
    ∑ y ∈ univ.filter (fun y => χ F y = 1), f y + ∑ y ∈ univ.filter (fun y => χ F y = -1), f y =
      ∑ y, f y - f 0 := by
  have pt : ∀ y, f y = ((if χ F y = 1 then f y else 0) + (if χ F y = -1 then f y else 0)) +
      (if y = 0 then f y else 0) := by
    intro y
    rcases chi_cases y with h | h | h
    · have hy := (chi_eq_zero_iff y).mp h; subst hy; simp [h]
    · have hy : y ≠ 0 := fun hy => by rw [hy, Paley.chi_zero] at h; norm_num at h
      simp [h, hy]
    · have hy : y ≠ 0 := fun hy => by rw [hy, Paley.chi_zero] at h; norm_num at h
      simp [h, hy]
  have e : ∑ y, f y = ∑ y, (((if χ F y = 1 then f y else 0) + (if χ F y = -1 then f y else 0)) +
      (if y = 0 then f y else 0)) := Finset.sum_congr rfl (fun y _ => pt y)
  rw [e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' univ (0 : F) f,
    Finset.sum_filter, Finset.sum_filter]
  simp

lemma diff_sum (f : F → ℤ) :
    ∑ y ∈ univ.filter (fun y => χ F y = 1), f y - ∑ y ∈ univ.filter (fun y => χ F y = -1), f y =
      ∑ y, χ F y * f y := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rcases chi_cases y with h | h | h <;> simp [h]

variable (F) in
abbrev Sq := {x : F // χ F x = 1}
variable (F) in
abbrev NSq := {x : F // χ F x = -1}

lemma card_sq_nsq (hF : ringChar F ≠ 2) :
    Fintype.card (Sq F) = Fintype.card (NSq F) ∧
      Fintype.card (Sq F) + Fintype.card (NSq F) = Fintype.card F - 1 := by
  have hs : Fintype.card (Sq F) = (univ.filter (fun y : F => χ F y = 1)).card :=
    Fintype.card_subtype _
  have hn : Fintype.card (NSq F) = (univ.filter (fun y : F => χ F y = -1)).card :=
    Fintype.card_subtype _
  have h1 := split_sum (F := F) (fun _ => 1)
  have h2 := diff_sum (F := F) (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h1 h2
  rw [Paley.chi_sum hF] at h2
  have hc : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [hs, hn]
  constructor
  · exact_mod_cast (sub_eq_zero.mp h2)
  · have : ((univ.filter (fun y : F => χ F y = 1)).card : ℤ) +
        (univ.filter (fun y : F => χ F y = -1)).card = (Fintype.card F : ℤ) - 1 := h1
    omega

lemma sum_sq {m : ℕ} (σ : Fin m ≃ Sq F) (f : F → ℤ) :
    ∑ b, f (σ b) = ∑ y ∈ univ.filter (fun y => χ F y = 1), f y := by
  exact (Equiv.sum_comp σ (fun y : Sq F => f y.1)).trans
    (Finset.sum_subtype _ (fun x => by simp) (fun x => f x)).symm

lemma sum_nsq {m : ℕ} (τ : Fin m ≃ NSq F) (f : F → ℤ) :
    ∑ b, f (τ b) = ∑ y ∈ univ.filter (fun y => χ F y = -1), f y := by
  exact (Equiv.sum_comp τ (fun y : NSq F => f y.1)).trans
    (Finset.sum_subtype _ (fun x => by simp) (fun x => f x)).symm

/-! ### Correlation facts (q ≡ 1 mod 4) -/

section conf

variable (hq : Fintype.card F % 4 = 1)
include hq

lemma hF_of : ringChar F ≠ 2 := Paley.ringChar_ne_two_of_odd (by omega)

lemma chi_symm (x y : F) : χ F (y - x) = χ F (x - y) := by
  rw [Paley.chi_swap x y, Paley.chi_neg_one_of_one hq, one_mul]

lemma corr0 {x : F} (hx : x ≠ 0) : ∑ y, χ F y * χ F (x - y) = -1 := by
  have h := Paley.chi_diff_corr (hF_of hq) 0 x
  rw [if_neg (Ne.symm hx)] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [chi_symm hq y 0, sub_zero]

/-- Row sums of `Q` over squares (`P`) and nonsquares (`R`). -/
lemma rowPR (x : F) :
    ∑ y ∈ univ.filter (fun y => χ F y = 1), χ F (x - y) +
        ∑ y ∈ univ.filter (fun y => χ F y = -1), χ F (x - y) = -χ F x := by
  rw [split_sum, Paley.chi_row_sum (hF_of hq), sub_zero, zero_sub]

lemma rowPR' {x : F} (hx : x ≠ 0) :
    ∑ y ∈ univ.filter (fun y => χ F y = 1), χ F (x - y) -
        ∑ y ∈ univ.filter (fun y => χ F y = -1), χ F (x - y) = -1 := by
  rw [diff_sum, corr0 hq hx]

lemma prodPR (x z : F) :
    ∑ y ∈ univ.filter (fun y => χ F y = 1), χ F (x - y) * χ F (z - y) +
        ∑ y ∈ univ.filter (fun y => χ F y = -1), χ F (x - y) * χ F (z - y) =
      (if x = z then (Fintype.card F : ℤ) - 1 else -1) - χ F x * χ F z := by
  rw [split_sum, Paley.chi_diff_corr (hF_of hq), sub_zero, sub_zero]

end conf

/-! ### The conference blocks -/

section blocks

variable {m : ℕ} (σ : Fin m ≃ Sq F) (τ : Fin m ≃ NSq F)

def C1 : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a b => -χ F ((σ a : F) - σ b)
def C2 : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a b => χ F ((σ a : F) - τ b)
def C4 : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a b => χ F ((τ a : F) - τ b)

variable {σ τ}

lemma sq_ne_zero (a : Fin m) : ((σ a : F)) ≠ 0 := fun h => by
  have := (σ a).2; rw [h, Paley.chi_zero] at this; norm_num at this
lemma nsq_ne_zero (a : Fin m) : ((τ a : F)) ≠ 0 := fun h => by
  have := (τ a).2; rw [h, Paley.chi_zero] at this; norm_num at this
lemma sq_ne_nsq (a b : Fin m) : ((σ a : F)) ≠ τ b := fun h => by
  have h1 := (σ a).2; have h2 := (τ b).2; rw [h] at h1; rw [h1] at h2; norm_num at h2

variable (hq : Fintype.card F % 4 = 1) (hm : 2 * m + 1 = Fintype.card F)
include hq

lemma rowP_sq (x : F) (hx : χ F x = 1) :
    ∑ y ∈ univ.filter (fun y => χ F y = 1), χ F (x - y) = -1 ∧
      ∑ y ∈ univ.filter (fun y => χ F y = -1), χ F (x - y) = 0 := by
  have hx0 : x ≠ 0 := fun h => by rw [h, Paley.chi_zero] at hx; norm_num at hx
  have h1 := rowPR hq x; have h2 := rowPR' hq hx0; rw [hx] at h1
  constructor <;> omega

lemma rowP_nsq (x : F) (hx : χ F x = -1) :
    ∑ y ∈ univ.filter (fun y => χ F y = 1), χ F (x - y) = 0 ∧
      ∑ y ∈ univ.filter (fun y => χ F y = -1), χ F (x - y) = 1 := by
  have hx0 : x ≠ 0 := fun h => by rw [h, Paley.chi_zero] at hx; norm_num at hx
  have h1 := rowPR hq x; have h2 := rowPR' hq hx0; rw [hx] at h1
  constructor <;> omega

lemma r1_C1 (a : Fin m) : ∑ b, C1 σ a b = 1 := by
  simp only [C1, Matrix.of_apply, Finset.sum_neg_distrib]
  rw [sum_sq σ (fun y => χ F ((σ a : F) - y)), (rowP_sq hq _ (σ a).2).1]; norm_num

lemma r2_C2 (a : Fin m) : ∑ b, C2 σ τ a b = 0 := by
  simp only [C2, Matrix.of_apply]
  rw [sum_nsq τ (fun y => χ F ((σ a : F) - y)), (rowP_sq hq _ (σ a).2).2]

lemma r4_C4 (a : Fin m) : ∑ b, C4 τ a b = 1 := by
  simp only [C4, Matrix.of_apply]
  rw [sum_nsq τ (fun y => χ F ((τ a : F) - y)), (rowP_nsq hq _ (τ a).2).2]

lemma r2t_C2 (b : Fin m) : ∑ a, C2 σ τ a b = 0 := by
  simp only [C2, Matrix.of_apply]
  rw [sum_sq σ (fun y => χ F (y - (τ b : F)))]
  have e : ∀ y : F, χ F (y - (τ b : F)) = χ F ((τ b : F) - y) := fun y => chi_symm hq _ _
  simp only [e]
  exact (rowP_nsq hq _ (τ b).2).1

omit hq in
lemma Jm_apply (a c : Fin m) : Jm m a c = 1 := rfl

include hm in
lemma hC11 : C1 σ * (C1 σ)ᵀ + C2 σ τ * (C2 σ τ)ᵀ = ((2 * m + 1 : ℕ) : ℤ) • 1 - 2 • Jm m := by
  ext a c
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, C1, C2, Matrix.of_apply,
    neg_mul_neg, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Jm_apply, smul_eq_mul]
  rw [sum_sq σ (fun y => χ F ((σ a : F) - y) * χ F ((σ c : F) - y)),
    sum_nsq τ (fun y => χ F ((σ a : F) - y) * χ F ((σ c : F) - y)), prodPR hq, (σ a).2, (σ c).2]
  have hinj : ((σ a : F) = σ c) ↔ a = c := by
    constructor
    · intro e; exact σ.injective (Subtype.ext e)
    · rintro rfl; rfl
  rw [← hm]; by_cases h : a = c
  · simp [h]; push_cast; ring
  · have h' : ¬ (σ a : F) = σ c := fun e => h (hinj.mp e)
    simp [h, h']

include hm in
lemma hC22 : (C2 σ τ)ᵀ * C2 σ τ + C4 τ * (C4 τ)ᵀ = ((2 * m + 1 : ℕ) : ℤ) • 1 - 2 • Jm m := by
  ext a c
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, C2, C4, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Jm_apply, smul_eq_mul]
  have e : ∀ (b : Fin m) (u : Fin m), χ F ((σ b : F) - τ u) = χ F ((τ u : F) - σ b) :=
    fun b u => chi_symm hq _ _
  simp only [e]
  rw [sum_sq σ (fun y => χ F ((τ a : F) - y) * χ F ((τ c : F) - y)),
    sum_nsq τ (fun y => χ F ((τ a : F) - y) * χ F ((τ c : F) - y)), prodPR hq, (τ a).2, (τ c).2]
  have hinj : ((τ a : F) = τ c) ↔ a = c := by
    constructor
    · intro e; exact τ.injective (Subtype.ext e)
    · rintro rfl; rfl
  rw [← hm]; by_cases h : a = c
  · simp [h]; push_cast; ring
  · have h' : ¬ (τ a : F) = τ c := fun e => h (hinj.mp e)
    simp [h, h']

lemma hC12 : C1 σ * C2 σ τ = C2 σ τ * (C4 τ)ᵀ := by
  ext a c
  simp only [Matrix.mul_apply, transpose_apply, C1, C2, C4, Matrix.of_apply]
  have e : ∀ b : Fin m, χ F ((σ b : F) - τ c) = χ F ((τ c : F) - σ b) := fun b => chi_symm hq _ _
  simp only [e]
  have key := prodPR hq (σ a : F) (τ c : F)
  rw [← sum_sq σ (fun y => χ F ((σ a : F) - y) * χ F ((τ c : F) - y)),
    ← sum_nsq τ (fun y => χ F ((σ a : F) - y) * χ F ((τ c : F) - y)), (σ a).2, (τ c).2,
    if_neg (sq_ne_nsq a c)] at key
  have : ∑ b, -χ F ((σ a : F) - σ b) * χ F ((τ c : F) - σ b) =
      -∑ b, χ F ((σ a : F) - σ b) * χ F ((τ c : F) - σ b) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [this]; linarith

end blocks

end Miyamoto
