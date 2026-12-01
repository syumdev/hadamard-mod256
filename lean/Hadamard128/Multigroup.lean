import Hadamard128.GS

/-!
# Lemma A, part 2: multigroup Goethals–Seidel theorem

Groups `a : Fin g` of sizes `m a`; index set `Σ a, ZMod (m a)`, `L = Σ m a`.
For words `w a i : ZMod (m a) → ℤ` (`i : Fin 4`) the generator `A_i` has diagonal blocks
`W[x,y] = w(y - x)` and all-ones off-diagonal blocks (`A_apply_eq`, `A_apply_ne`), and `R` is the
block-diagonal reversal `x ↦ -x`.  Under the source's premises 1–3 (mod `M`) the GS array is an
`MH_M(4L)`.
-/

open Matrix

namespace Hadamard128

section Multigroup

variable {g : ℕ} {m : Fin g → ℕ} [∀ a, NeZero (m a)]

/-- all-ones matrix on the multigroup index -/
def Jm : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ := of fun _ _ => 1

/-- Block circulant `circulant (v a)` on the diagonal blocks, all ones off the diagonal blocks. -/
def mg (v : ∀ a, ZMod (m a) → ℤ) : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ :=
  blockDiagonal' (fun a => circulant (fun t => v a t - 1)) + Jm

def revv (v : ∀ a, ZMod (m a) → ℤ) : ∀ a, ZMod (m a) → ℤ := fun a t => v a (-t)

/-- block-diagonal reversal permutation -/
def Rmat : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ :=
  blockDiagonal' (fun a => of fun x y : ZMod (m a) => if y = -x then (1 : ℤ) else 0)

lemma mg_apply_eq (v : ∀ a, ZMod (m a) → ℤ) (a : Fin g) (x y : ZMod (m a)) :
    mg v ⟨a, x⟩ ⟨a, y⟩ = v a (x - y) := by
  simp [mg, Jm, circulant_apply]

lemma mg_apply_ne (v : ∀ a, ZMod (m a) → ℤ) {a b : Fin g} (x : ZMod (m a)) (y : ZMod (m b))
    (h : a ≠ b) : mg v ⟨a, x⟩ ⟨b, y⟩ = 1 := by
  simp [mg, Jm, blockDiagonal'_apply_ne _ _ _ h]

lemma mg_transpose (v : ∀ a, ZMod (m a) → ℤ) : (mg v)ᵀ = mg (revv v) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases h : a = b
  · subst h; simp [mg_apply_eq, revv, neg_sub]
  · rw [transpose_apply, mg_apply_ne _ _ _ (Ne.symm h), mg_apply_ne _ _ _ h]

lemma sum_sub_left {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (x : ZMod n) :
    ∑ z, f (x - z) = ∑ t, f t :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)

lemma sum_sub_right {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (x : ZMod n) :
    ∑ z, f (z - x) = ∑ t, f t :=
  Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)

lemma bd_row_apply {κ : Fin g → Type*} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (X : ∀ a, Matrix (κ a) (κ a) ℤ) (Y : Matrix (Σ a, κ a) (Σ a, κ a) ℤ) (a : Fin g) (x : κ a) (j) :
    (blockDiagonal' X * Y) ⟨a, x⟩ j = ∑ z, X a x z * Y ⟨a, z⟩ j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    exact Finset.sum_eq_zero fun z _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hc), zero_mul]
  · simp

lemma bd_col_apply {κ : Fin g → Type*} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (Y : Matrix (Σ a, κ a) (Σ a, κ a) ℤ) (X : ∀ a, Matrix (κ a) (κ a) ℤ) (i) (b : Fin g) (y : κ b) :
    (Y * blockDiagonal' X) i ⟨b, y⟩ = ∑ z, Y i ⟨b, z⟩ * X b z y := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    exact Finset.sum_eq_zero fun z _ => by rw [blockDiagonal'_apply_ne _ _ _ hc, mul_zero]
  · simp

/-- Product entries of multigroup matrices (exact over `ℤ`). -/
lemma mg_mul_apply (v u : ∀ a, ZMod (m a) → ℤ) (a : Fin g) (x : ZMod (m a)) (b : Fin g)
    (y : ZMod (m b)) :
    (mg v * mg u) ⟨a, x⟩ ⟨b, y⟩
      = blockDiagonal' (fun a => circulant (fun t => v a t - 1) * circulant (fun t => u a t - 1))
          ⟨a, x⟩ ⟨b, y⟩
        + ((∑ t, v a t) - m a) + ((∑ t, u b t) - m b) + ∑ c, (m c : ℤ) := by
  simp only [mg, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, ← blockDiagonal'_mul]
  have e1 : (blockDiagonal' (fun a => circulant (fun t => v a t - 1)) * Jm :
      Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) ⟨a, x⟩ ⟨b, y⟩
      = (∑ t, v a t) - m a := by
    rw [bd_row_apply]
    simp only [Jm, of_apply, mul_one, circulant_apply, Finset.sum_sub_distrib, sum_sub_left,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have e2 : (Jm * blockDiagonal' (fun a => circulant (fun t => u a t - 1)) :
      Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) ⟨a, x⟩ ⟨b, y⟩
      = (∑ t, u b t) - m b := by
    rw [bd_col_apply]
    simp only [Jm, of_apply, one_mul, circulant_apply, Finset.sum_sub_distrib, sum_sub_right,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have e3 : (Jm * Jm : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) ⟨a, x⟩ ⟨b, y⟩
      = ∑ c, (m c : ℤ) := by
    simp [Jm, Matrix.mul_apply, Fintype.sum_sigma, ZMod.card]
  rw [e1, e2, e3]; ring

/-! ### The reversal `R` -/

lemma mul_Rmat_apply (X : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) (i) (b : Fin g)
    (y : ZMod (m b)) : (X * Rmat : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) i ⟨b, y⟩ = X i ⟨b, -y⟩ := by
  unfold Rmat; rw [bd_col_apply]
  have : ∀ z : ZMod (m b), (y = -z) ↔ (z = -y) := fun z => by
    constructor <;> intro h <;> subst h <;> simp
  simp only [of_apply, mul_ite, mul_one, mul_zero, this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Rmat_mul_apply (X : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) (a : Fin g)
    (x : ZMod (m a)) (j) : (Rmat * X : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) ⟨a, x⟩ j = X ⟨a, -x⟩ j := by
  unfold Rmat; rw [bd_row_apply]
  simp only [of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Rmat_sq : (Rmat : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) * Rmat = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Rmat_mul_apply]
  by_cases h : a = b
  · subst h
    simp only [Rmat, blockDiagonal'_apply_eq, of_apply, neg_neg]
    by_cases hxy : y = x
    · subst hxy; simp [one_apply_eq]
    · rw [if_neg hxy, one_apply_ne]
      intro h'; exact hxy (eq_of_heq (Sigma.mk.inj_iff.mp h').2).symm
  · unfold Rmat; rw [blockDiagonal'_apply_ne _ _ _ h, one_apply_ne]
    intro h'; exact h (congrArg Sigma.fst h')

lemma Rmat_transpose : (Rmat : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ)ᵀ = Rmat := by
  unfold Rmat; rw [blockDiagonal'_transpose]
  congr 1; funext a; ext x y
  simp only [transpose_apply, of_apply]
  have : (x = -y) ↔ (y = -x) := by constructor <;> intro h <;> subst h <;> simp
  simp only [this]

lemma mg_mul_Rmat (v : ∀ a, ZMod (m a) → ℤ) : mg v * (Rmat : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) = Rmat * (mg v)ᵀ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [mul_Rmat_apply, Rmat_mul_apply, mg_transpose]
  by_cases h : a = b
  · subst h; simp only [mg_apply_eq, revv]; congr 1; ring
  · rw [mg_apply_ne _ _ _ h, mg_apply_ne _ _ _ h]

/-! ### Commutation mod `M` -/

lemma mg_comm_mod (M : ℕ) (v u : ∀ a, ZMod (m a) → ℤ)
    (h : ∀ a b, a ≠ b → (((∑ t, v a t) - ∑ t, v b t : ℤ) : ZMod M) = (((∑ t, u a t) - ∑ t, u b t : ℤ) : ZMod M)) :
    modM M (mg v) * modM M (mg u) = modM M (mg u) * modM M (mg v) := by
  rw [← modM_mul, ← modM_mul]
  have hbd : blockDiagonal' (fun a => circulant (fun t => v a t - 1) * circulant (fun t => u a t - 1))
      = blockDiagonal' (fun a => circulant (fun t => u a t - 1) * circulant (fun t => v a t - 1)) := by
    congr 1; funext a; exact circulant_mul_comm _ _
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [modM, map_apply, Int.coe_castRingHom]
  rw [mg_mul_apply, mg_mul_apply, hbd]
  by_cases hab : a = b
  · subst hab; push_cast; ring
  · have := h a b hab
    push_cast at this ⊢
    linear_combination this

/-! ### Generators from words -/

/-- `vec w i false = t ↦ w(-t)` (so `circulant` gives `w(y-x)`), `vec w i true = w`. -/
def vec (w : ∀ a, Fin 4 → ZMod (m a) → ℤ) (i : Fin 4) (f : Bool) : ∀ a, ZMod (m a) → ℤ :=
  fun a t => if f then w a i t else w a i (-t)

/-- The generator `A_i`. -/
def genA (w : ∀ a, Fin 4 → ZMod (m a) → ℤ) (i : Fin 4) : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ :=
  mg (vec w i false)

lemma genA_apply_eq (w : ∀ a, Fin 4 → ZMod (m a) → ℤ) (i a) (x y : ZMod (m a)) :
    genA w i ⟨a, x⟩ ⟨a, y⟩ = w a i (y - x) := by
  simp [genA, mg_apply_eq, vec]

lemma genA_apply_ne (w : ∀ a, Fin 4 → ZMod (m a) → ℤ) (i) {a b : Fin g} (x : ZMod (m a))
    (y : ZMod (m b)) (h : a ≠ b) : genA w i ⟨a, x⟩ ⟨b, y⟩ = 1 :=
  mg_apply_ne _ _ _ h

lemma genA_transpose (w : ∀ a, Fin 4 → ZMod (m a) → ℤ) (i) : (genA w i)ᵀ = mg (vec w i true) := by
  rw [genA, mg_transpose]; congr 1; funext a t; simp [revv, vec]

lemma sum_vec (w : ∀ a, Fin 4 → ZMod (m a) → ℤ) (i f a) : ∑ t, vec w i f a t = ∑ t, w a i t := by
  cases f
  · exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun t => by simp [vec])
  · simp [vec]

lemma mg_pm (v : ∀ a, ZMod (m a) → ℤ) (hv : ∀ a t, v a t = 1 ∨ v a t = -1) : IsPM (mg v) := by
  rintro ⟨a, x⟩ ⟨b, y⟩
  by_cases h : a = b
  · subst h; rw [mg_apply_eq]; exact hv _ _
  · rw [mg_apply_ne _ _ _ h]; simp

lemma pm_mul_Rmat {X : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ} (hX : IsPM X) :
    IsPM (X * Rmat : Matrix (Σ a, ZMod (m a)) (Σ a, ZMod (m a)) ℤ) := by
  rintro i ⟨b, y⟩; rw [mul_Rmat_apply]; exact hX _ _

lemma pm_neg {ι : Type*} {X : Matrix ι ι ℤ} (hX : IsPM X) : IsPM (-X) := by
  intro i j; rcases hX i j with h | h <;> simp [h]

/-! ### Gram sum -/

lemma gram_entry (w : ∀ a, Fin 4 → ZMod (m a) → ℤ) (i : Fin 4) (a : Fin g) (x : ZMod (m a))
    (b : Fin g) (y : ZMod (m b)) :
    (genA w i * (genA w i)ᵀ) ⟨a, x⟩ ⟨b, y⟩
      = blockDiagonal' (fun a => circulant (fun t => w a i (-t) - 1) * circulant (fun t => w a i t - 1))
          ⟨a, x⟩ ⟨b, y⟩
        + ((∑ t, w a i t) - m a) + ((∑ t, w b i t) - m b) + ∑ c, (m c : ℤ) := by
  rw [genA_transpose, genA, mg_mul_apply, sum_vec, sum_vec]
  rfl

lemma circ_prod_apply {n : ℕ} [NeZero n] (f : ZMod n → ℤ) (x y : ZMod n) :
    (circulant (fun t => f (-t) - 1) * circulant (fun t => f t - 1)) x y
      = (∑ z, f (z - x) * f (z - y)) - 2 * (∑ t, f t) + n := by
  simp only [Matrix.mul_apply, circulant_apply, neg_sub]
  simp only [sub_mul, mul_sub, mul_one, one_mul, Finset.sum_sub_distrib, sum_sub_right,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

end Multigroup

end Hadamard128
