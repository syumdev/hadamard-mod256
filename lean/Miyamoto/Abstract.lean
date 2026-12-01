import Hadamard128.Basic
import Mathlib.Tactic

/-!
# Miyamoto's construction (Miyamoto 1991, "Miyamoto I"): abstract block algebra

Let `m ≥ 1`, `q = 2m + 1`. Inputs:

* `C1 C2 C4 : Matrix (Fin m) (Fin m) ℤ`: the blocks of a normalized symmetric conference matrix
  of order `q + 1` (see `Miyamoto.Field`), with `C1`, `C4` zero on the diagonal and `±1` off it,
  `C2` all `±1`, row sums `C1 1 = 1`, `C4 1 = 1`, `C2 1 = 0`, `C2ᵀ 1 = 0` and
  `C1 C1ᵀ + C2 C2ᵀ = q I - 2 J`, `C2ᵀ C2 + C4 C4ᵀ = q I - 2 J`, `C1 C2 = C2 C4ᵀ`;
* `K1 K2 K3 K4 : Matrix (Fin m) (Fin m) ℤ`, `±1`: the blocks of a Hadamard matrix of order `2m`
  (with `K3` negated), i.e. the block identities of `K Kᵀ = 2m I` and `Kᵀ K = 2m I`.

The output (as in Sage's `hadamard_matrix_miyamoto_construction`) is indexed by
`Fin 4 × Option (Fin 2 × Fin m)` (order `4q`):
`H (I,a) (J,b) = ε I J * B I J a b`, where `ε` is a skew Hadamard matrix of order 4,
`B I J none none = 1`, `B I J none _ = B I J _ none = c I J` (`-1` on the diagonal, else `1`) and
`B I J (u,x) (v,y) = U I J x y + s u v * V I J x y` with `s u v = ±1` (`+1` iff `u = v`).

`miy_gram` : `H Hᵀ = 4q I` exactly over `ℤ`; `miy_pm` : `H` is `±1`.
-/

open Matrix Finset

namespace Miyamoto

variable {m : ℕ}

/-- A skew Hadamard matrix of order 4 (the block sign pattern). -/
def eps : Fin 4 → Fin 4 → ℤ := ![![1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, -1, 1, 1], ![-1, 1, -1, 1]]

def cc (I J : Fin 4) : ℤ := if I = J then -1 else 1

def sg (u v : Fin 2) : ℤ := if u = v then 1 else -1

section blocks
variable (C1 C2 C4 K1 K2 K3 K4 : Matrix (Fin m) (Fin m) ℤ)

def U : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℤ :=
  ![![C1, C2, 0, 0], ![C2ᵀ, C4, 0, 0], ![0, 0, C1, C2], ![0, 0, C2ᵀ, C4]]

def V : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℤ :=
  ![![1, 0, K1, K2], ![0, 1, K3, K4], ![K1ᵀ, K3ᵀ, 1, 0], ![K2ᵀ, K4ᵀ, 0, 1]]

/-- Inner blocks. -/
def B (I J : Fin 4) : Option (Fin 2 × Fin m) → Option (Fin 2 × Fin m) → ℤ
  | none, none => 1
  | none, some _ => cc I J
  | some _, none => cc I J
  | some (u, x), some (v, y) => U C1 C2 C4 I J x y + sg u v * V K1 K2 K3 K4 I J x y

/-- Miyamoto's matrix of order `4 (2m + 1)`. -/
def miyH : Matrix (Fin 4 × Option (Fin 2 × Fin m)) (Fin 4 × Option (Fin 2 × Fin m)) ℤ :=
  fun p r => eps p.1 r.1 * B C1 C2 C4 K1 K2 K3 K4 p.1 r.1 p.2 r.2

end blocks

variable {C1 C2 C4 K1 K2 K3 K4 : Matrix (Fin m) (Fin m) ℤ}

@[simp] lemma eps_00 : eps 0 0 = 1 := rfl
@[simp] lemma eps_01 : eps 0 1 = 1 := rfl
@[simp] lemma eps_02 : eps 0 2 = 1 := rfl
@[simp] lemma eps_03 : eps 0 3 = 1 := rfl
@[simp] lemma eps_10 : eps 1 0 = -1 := rfl
@[simp] lemma eps_11 : eps 1 1 = 1 := rfl
@[simp] lemma eps_12 : eps 1 2 = 1 := rfl
@[simp] lemma eps_13 : eps 1 3 = -1 := rfl
@[simp] lemma eps_20 : eps 2 0 = -1 := rfl
@[simp] lemma eps_21 : eps 2 1 = -1 := rfl
@[simp] lemma eps_22 : eps 2 2 = 1 := rfl
@[simp] lemma eps_23 : eps 2 3 = 1 := rfl
@[simp] lemma eps_30 : eps 3 0 = -1 := rfl
@[simp] lemma eps_31 : eps 3 1 = 1 := rfl
@[simp] lemma eps_32 : eps 3 2 = -1 := rfl
@[simp] lemma eps_33 : eps 3 3 = 1 := rfl
@[simp] lemma U_00 : U C1 C2 C4 0 0 = C1 := rfl
@[simp] lemma U_01 : U C1 C2 C4 0 1 = C2 := rfl
@[simp] lemma U_02 : U C1 C2 C4 0 2 = 0 := rfl
@[simp] lemma U_03 : U C1 C2 C4 0 3 = 0 := rfl
@[simp] lemma U_10 : U C1 C2 C4 1 0 = C2ᵀ := rfl
@[simp] lemma U_11 : U C1 C2 C4 1 1 = C4 := rfl
@[simp] lemma U_12 : U C1 C2 C4 1 2 = 0 := rfl
@[simp] lemma U_13 : U C1 C2 C4 1 3 = 0 := rfl
@[simp] lemma U_20 : U C1 C2 C4 2 0 = 0 := rfl
@[simp] lemma U_21 : U C1 C2 C4 2 1 = 0 := rfl
@[simp] lemma U_22 : U C1 C2 C4 2 2 = C1 := rfl
@[simp] lemma U_23 : U C1 C2 C4 2 3 = C2 := rfl
@[simp] lemma U_30 : U C1 C2 C4 3 0 = 0 := rfl
@[simp] lemma U_31 : U C1 C2 C4 3 1 = 0 := rfl
@[simp] lemma U_32 : U C1 C2 C4 3 2 = C2ᵀ := rfl
@[simp] lemma U_33 : U C1 C2 C4 3 3 = C4 := rfl
@[simp] lemma V_00 : V K1 K2 K3 K4 0 0 = 1 := rfl
@[simp] lemma V_01 : V K1 K2 K3 K4 0 1 = 0 := rfl
@[simp] lemma V_02 : V K1 K2 K3 K4 0 2 = K1 := rfl
@[simp] lemma V_03 : V K1 K2 K3 K4 0 3 = K2 := rfl
@[simp] lemma V_10 : V K1 K2 K3 K4 1 0 = 0 := rfl
@[simp] lemma V_11 : V K1 K2 K3 K4 1 1 = 1 := rfl
@[simp] lemma V_12 : V K1 K2 K3 K4 1 2 = K3 := rfl
@[simp] lemma V_13 : V K1 K2 K3 K4 1 3 = K4 := rfl
@[simp] lemma V_20 : V K1 K2 K3 K4 2 0 = K1ᵀ := rfl
@[simp] lemma V_21 : V K1 K2 K3 K4 2 1 = K3ᵀ := rfl
@[simp] lemma V_22 : V K1 K2 K3 K4 2 2 = 1 := rfl
@[simp] lemma V_23 : V K1 K2 K3 K4 2 3 = 0 := rfl
@[simp] lemma V_30 : V K1 K2 K3 K4 3 0 = K2ᵀ := rfl
@[simp] lemma V_31 : V K1 K2 K3 K4 3 1 = K4ᵀ := rfl
@[simp] lemma V_32 : V K1 K2 K3 K4 3 2 = 0 := rfl
@[simp] lemma V_33 : V K1 K2 K3 K4 3 3 = 1 := rfl
/-! ### Scalar sign identities (finite, by `decide`) -/

lemma eps_orth : ∀ I K : Fin 4, ∑ J, eps I J * eps K J = if I = K then 4 else 0 := by decide

lemma eps_cc_orth : ∀ I K : Fin 4, ∑ J, eps I J * eps K J * (cc I J * cc K J) =
    if I = K then 4 else 0 := by decide

lemma eps_mix : ∀ I K : Fin 4,
    ∑ J, eps I J * eps K J * (cc K J + 2 * cc I J * (if K = J then 1 else 0)) = 0 := by decide

lemma eps_mix' : ∀ I K : Fin 4,
    ∑ J, eps I J * eps K J * (cc I J + 2 * cc K J * (if I = J then 1 else 0)) = 0 := by decide

lemma sg_sum (u : Fin 2) : ∑ v, sg u v = 0 := by fin_cases u <;> simp [sg, Fin.sum_univ_two]

lemma sg_sum' (w : Fin 2) : ∑ v, sg w v = 0 := sg_sum w

lemma sg_prod (u w : Fin 2) : ∑ v, sg u v * sg w v = 2 * sg u w := by
  fin_cases u <;> fin_cases w <;> simp [sg, Fin.sum_univ_two]

/-! ### Hypotheses and block identities -/

/-- The all-ones matrix. -/
def Jm (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun _ _ => 1

structure Hyp (C1 C2 C4 K1 K2 K3 K4 : Matrix (Fin m) (Fin m) ℤ) : Prop where
  hC11 : C1 * C1ᵀ + C2 * C2ᵀ = ((2 * m + 1 : ℕ) : ℤ) • 1 - 2 • Jm m
  hC22 : C2ᵀ * C2 + C4 * C4ᵀ = ((2 * m + 1 : ℕ) : ℤ) • 1 - 2 • Jm m
  hC12 : C1 * C2 = C2 * C4ᵀ
  hK11 : K1 * K1ᵀ + K2 * K2ᵀ = ((2 * m : ℕ) : ℤ) • 1
  hK22 : K3 * K3ᵀ + K4 * K4ᵀ = ((2 * m : ℕ) : ℤ) • 1
  hK12 : K1 * K3ᵀ = K2 * K4ᵀ
  hKt11 : K1ᵀ * K1 + K3ᵀ * K3 = ((2 * m : ℕ) : ℤ) • 1
  hKt22 : K2ᵀ * K2 + K4ᵀ * K4 = ((2 * m : ℕ) : ℤ) • 1
  hKt12 : K1ᵀ * K2 = K3ᵀ * K4
  r1 : ∀ x, ∑ y, C1 x y = 1
  r4 : ∀ x, ∑ y, C4 x y = 1
  r2 : ∀ x, ∑ y, C2 x y = 0
  r2t : ∀ y, ∑ x, C2 x y = 0
  d1 : ∀ x, C1 x x = 0
  d4 : ∀ x, C4 x x = 0
  p1 : ∀ x y, x ≠ y → (C1 x y = 1 ∨ C1 x y = -1)
  p4 : ∀ x y, x ≠ y → (C4 x y = 1 ∨ C4 x y = -1)
  p2 : ∀ x y, C2 x y = 1 ∨ C2 x y = -1
  k1 : ∀ x y, K1 x y = 1 ∨ K1 x y = -1
  k2 : ∀ x y, K2 x y = 1 ∨ K2 x y = -1
  k3 : ∀ x y, K3 x y = 1 ∨ K3 x y = -1
  k4 : ∀ x y, K4 x y = 1 ∨ K4 x y = -1

variable (C1 C2 C4 K1 K2 K3 K4) in
def UU (I K : Fin 4) : Matrix (Fin m) (Fin m) ℤ :=
  ∑ J, (eps I J * eps K J) • (U C1 C2 C4 I J * (U C1 C2 C4 K J)ᵀ)

variable (C1 C2 C4 K1 K2 K3 K4) in
def VV (I K : Fin 4) : Matrix (Fin m) (Fin m) ℤ :=
  ∑ J, (eps I J * eps K J) • (V K1 K2 K3 K4 I J * (V K1 K2 K3 K4 K J)ᵀ)

lemma UU_eq (h : Hyp C1 C2 C4 K1 K2 K3 K4) (I K : Fin 4) :
    UU C1 C2 C4 I K = if I = K then ((2 * m + 1 : ℕ) : ℤ) • 1 - 2 • Jm m else 0 := by
  have t12 : C2ᵀ * C1ᵀ = C4 * C2ᵀ := by
    have := congrArg Matrix.transpose h.hC12
    simpa [transpose_mul] using this
  fin_cases I <;> fin_cases K <;> simp [UU, Fin.sum_univ_four]
  all_goals first
    | simpa using h.hC11
    | simpa using h.hC22
    | (rw [h.hC12]; simp)
    | (rw [t12]; simp)

lemma VV_eq (h : Hyp C1 C2 C4 K1 K2 K3 K4) (I K : Fin 4) :
    VV K1 K2 K3 K4 I K = if I = K then ((2 * m + 1 : ℕ) : ℤ) • 1 else 0 := by
  have t12 : K3 * K1ᵀ = K4 * K2ᵀ := by
    have := congrArg Matrix.transpose h.hK12
    simpa [transpose_mul] using this
  have tt12 : K2ᵀ * K1 = K4ᵀ * K3 := by
    have := congrArg Matrix.transpose h.hKt12
    simpa [transpose_mul] using this
  fin_cases I <;> fin_cases K <;> simp [VV, Fin.sum_univ_four]
  all_goals first
    | (rw [add_assoc, h.hK11]; simp; abel)
    | (rw [add_assoc, h.hK22]; simp; abel)
    | simpa using h.hKt11
    | simpa using h.hKt22
    | (rw [h.hK12]; simp)
    | (rw [t12]; simp)
    | (rw [h.hKt12]; simp)
    | (rw [tt12]; simp)

/-! ### Inner sums over `Option (Fin 2 × Fin m)` -/

variable (C1 C2 C4 K1 K2 K3 K4) in
lemma S_nn (I J K : Fin 4) :
    ∑ b, B C1 C2 C4 K1 K2 K3 K4 I J none b * B C1 C2 C4 K1 K2 K3 K4 K J none b =
      1 + 2 * m * (cc I J * cc K J) := by
  rw [Fintype.sum_option]
  simp only [B, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, mul_one]
  push_cast; ring

variable (C1 C2 C4 K1 K2 K3 K4) in
lemma S_ns (I J K : Fin 4) (w : Fin 2) (z : Fin m) :
    ∑ b, B C1 C2 C4 K1 K2 K3 K4 I J none b * B C1 C2 C4 K1 K2 K3 K4 K J (some (w, z)) b =
      cc K J + 2 * cc I J * ∑ y, U C1 C2 C4 K J z y := by
  rw [Fintype.sum_option]
  simp only [B, Fintype.sum_prod_type, Fin.sum_univ_two, one_mul]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  fin_cases w <;> simp [sg] <;> ring

variable (C1 C2 C4 K1 K2 K3 K4) in
lemma S_sn (I J K : Fin 4) (u : Fin 2) (x : Fin m) :
    ∑ b, B C1 C2 C4 K1 K2 K3 K4 I J (some (u, x)) b * B C1 C2 C4 K1 K2 K3 K4 K J none b =
      cc I J + 2 * cc K J * ∑ y, U C1 C2 C4 I J x y := by
  rw [Fintype.sum_option]
  simp only [B, Fintype.sum_prod_type, Fin.sum_univ_two, mul_one]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  fin_cases u <;> simp [sg] <;> ring

variable (C1 C2 C4 K1 K2 K3 K4) in
lemma S_ss (I J K : Fin 4) (u w : Fin 2) (x z : Fin m) :
    ∑ b, B C1 C2 C4 K1 K2 K3 K4 I J (some (u, x)) b * B C1 C2 C4 K1 K2 K3 K4 K J (some (w, z)) b =
      cc I J * cc K J + 2 * (U C1 C2 C4 I J * (U C1 C2 C4 K J)ᵀ) x z +
        2 * sg u w * (V K1 K2 K3 K4 I J * (V K1 K2 K3 K4 K J)ᵀ) x z := by
  rw [Fintype.sum_option]
  simp only [B, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply, transpose_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  fin_cases u <;> fin_cases w <;> simp [sg] <;> ring

lemma U_row (h : Hyp C1 C2 C4 K1 K2 K3 K4) (K J : Fin 4) (z : Fin m) :
    ∑ y, U C1 C2 C4 K J z y = if K = J then 1 else 0 := by
  fin_cases K <;> fin_cases J <;> simp [h.r1 z, h.r4 z, h.r2 z, h.r2t z]

/-! ### The Gram matrix -/

theorem miy_gram (h : Hyp C1 C2 C4 K1 K2 K3 K4) :
    miyH C1 C2 C4 K1 K2 K3 K4 * (miyH C1 C2 C4 K1 K2 K3 K4)ᵀ =
      ((4 * (2 * m + 1) : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) := by
  ext ⟨I, a⟩ ⟨K, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, miyH]
  have hJ : ∀ J, ∑ b, eps I J * B C1 C2 C4 K1 K2 K3 K4 I J a b *
      (eps K J * B C1 C2 C4 K1 K2 K3 K4 K J c b) =
      eps I J * eps K J * ∑ b, B C1 C2 C4 K1 K2 K3 K4 I J a b * B C1 C2 C4 K1 K2 K3 K4 K J c b := by
    intro J; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => ?_); ring
  simp only [hJ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  rcases a with _ | ⟨u, x⟩ <;> rcases c with _ | ⟨w, z⟩
  · simp only [S_nn]
    have e1 : ∀ J, eps I J * eps K J * (1 + 2 * (m : ℤ) * (cc I J * cc K J)) =
        eps I J * eps K J + 2 * (m : ℤ) * (eps I J * eps K J * (cc I J * cc K J)) := by
      intro J; ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, eps_orth, eps_cc_orth]
    by_cases hIK : I = K <;> simp [hIK] <;> push_cast <;> ring
  · simp only [S_ns, U_row h]
    rw [eps_mix]; simp
  · simp only [S_sn, U_row h]
    rw [eps_mix']; simp
  · simp only [S_ss]
    have e1 : ∀ J, eps I J * eps K J * (cc I J * cc K J +
        2 * (U C1 C2 C4 I J * (U C1 C2 C4 K J)ᵀ) x z +
        2 * sg u w * (V K1 K2 K3 K4 I J * (V K1 K2 K3 K4 K J)ᵀ) x z) =
        eps I J * eps K J * (cc I J * cc K J) +
        2 * ((eps I J * eps K J) • (U C1 C2 C4 I J * (U C1 C2 C4 K J)ᵀ)) x z +
        2 * sg u w * ((eps I J * eps K J) • (V K1 K2 K3 K4 I J * (V K1 K2 K3 K4 K J)ᵀ)) x z := by
      intro J; simp only [Matrix.smul_apply, smul_eq_mul]; ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, eps_cc_orth]
    rw [← Matrix.sum_apply, ← Matrix.sum_apply]
    change _ + 2 * UU C1 C2 C4 I K x z + 2 * sg u w * VV K1 K2 K3 K4 I K x z = _
    rw [UU_eq h, VV_eq h]
    by_cases hIK : I = K
    · subst hIK
      simp only [if_true, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Jm,
        Matrix.of_apply, smul_eq_mul, true_and]
      by_cases hxz : x = z
      · subst hxz
        fin_cases u <;> fin_cases w <;> simp [sg] <;> push_cast <;> ring
      · fin_cases u <;> fin_cases w <;> simp [sg, hxz]
    · simp [hIK]

/-! ### `±1` entries -/

lemma eps_pm : ∀ I J : Fin 4, eps I J = 1 ∨ eps I J = -1 := by decide

lemma pm_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem miy_pm (h : Hyp C1 C2 C4 K1 K2 K3 K4) : Hadamard128.IsPM (miyH C1 C2 C4 K1 K2 K3 K4) := by
  rintro ⟨I, a⟩ ⟨J, b⟩
  refine pm_mul (eps_pm I J) ?_
  rcases a with _ | ⟨u, x⟩ <;> rcases b with _ | ⟨v, y⟩
  · simp [B]
  · simp only [B, cc]; split_ifs <;> simp
  · simp only [B, cc]; split_ifs <;> simp
  · have hs : sg u v = 1 ∨ sg u v = -1 := by unfold sg; split_ifs <;> simp
    simp only [B]
    have hd1 : ∀ x y, C1 x y + sg u v * (1 : Matrix (Fin m) (Fin m) ℤ) x y = 1 ∨
        C1 x y + sg u v * (1 : Matrix (Fin m) (Fin m) ℤ) x y = -1 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; rw [h.d1, Matrix.one_apply_eq, zero_add, mul_one]; exact hs
      · rw [Matrix.one_apply_ne hxy, mul_zero, add_zero]; exact h.p1 x y hxy
    have hd4 : ∀ x y, C4 x y + sg u v * (1 : Matrix (Fin m) (Fin m) ℤ) x y = 1 ∨
        C4 x y + sg u v * (1 : Matrix (Fin m) (Fin m) ℤ) x y = -1 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; rw [h.d4, Matrix.one_apply_eq, zero_add, mul_one]; exact hs
      · rw [Matrix.one_apply_ne hxy, mul_zero, add_zero]; exact h.p4 x y hxy
    have hK : ∀ t : ℤ, t = 1 ∨ t = -1 → (0 : ℤ) + sg u v * t = 1 ∨ 0 + sg u v * t = -1 :=
      fun t ht => by rw [zero_add]; exact pm_mul hs ht
    have hC : ∀ t : ℤ, t = 1 ∨ t = -1 → t + sg u v * 0 = 1 ∨ t + sg u v * 0 = -1 :=
      fun t ht => by rw [mul_zero, add_zero]; exact ht
    fin_cases I <;> fin_cases J
    all_goals first
      | exact hd1 x y | exact hd4 x y
      | exact hC _ (h.p2 _ _) | exact hC _ (h.p2 _ _)
      | exact hK _ (h.k1 _ _) | exact hK _ (h.k2 _ _) | exact hK _ (h.k3 _ _) | exact hK _ (h.k4 _ _)
      | exact hK _ (h.k1 _ _) | exact hK _ (h.k2 _ _)
      | exact hK _ (h.k3 _ _) | exact hK _ (h.k4 _ _)
      | exact hC _ (h.p2 y x)
      | exact hK _ (h.k1 y x) | exact hK _ (h.k2 y x) | exact hK _ (h.k3 y x) | exact hK _ (h.k4 y x)

end Miyamoto
