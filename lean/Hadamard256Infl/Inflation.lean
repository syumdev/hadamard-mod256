import Hadamard128.Basic

/-!
# Lemma 4 (general inflation)

Seed `H = [A B; C D]` indexed by `τ ⊕ ρ` (corner `τ`), fibre type `P` (`p = card P`),
`R = I_τ ⊗ 1_P` (`rep`), patch `K` indexed by `τ × P`, and
`H' = [K, R B; C Rᵀ, D]` indexed by `(τ × P) ⊕ ρ`.

Over any commutative ring: if `H Hᵀ = λ I`, `K Kᵀ = λ I + R (A Aᵀ - λ I) Rᵀ`,
`(K R - R A) Cᵀ = 0` and `(p - 1) C Cᵀ = 0`, then `H' H'ᵀ = λ I` (`inflate_gram`).
`isMH_inflate` is the `MH_m` version for integer matrices, and `cross_zero`, `ccT_zero` are the
binary sufficient conditions for the last two hypotheses.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {α : Type*} [CommRing α]
variable {τ ρ P : Type*} [Fintype τ] [Fintype ρ] [Fintype P] [DecidableEq τ] [DecidableEq ρ]
  [DecidableEq P]

/-- `R = I_τ ⊗ 1_P`. -/
def rep (α τ P : Type*) [CommRing α] [DecidableEq τ] : Matrix (τ × P) τ α :=
  of fun ip j => if ip.1 = j then 1 else 0

lemma rep_mul_apply {κ : Type*} (B : Matrix τ κ α) (i : τ) (x : P) (j : κ) :
    (rep α τ P * B) (i, x) j = B i j := by
  simp [rep, Matrix.mul_apply]

lemma mul_repT_apply {κ : Type*} (C : Matrix κ τ α) (k : κ) (i : τ) (x : P) :
    (C * (rep α τ P)ᵀ) k (i, x) = C k i := by
  simp [rep, Matrix.mul_apply]

lemma repT_rep : (rep α τ P)ᵀ * rep α τ P = (Fintype.card P : α) • (1 : Matrix τ τ α) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, transpose_apply, rep, of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma rep_map {α' : Type*} [CommRing α'] (f : α →+* α') :
    (rep α τ P).map f = rep α' τ P := by
  ext ⟨i, x⟩ j; simp [rep]

/-- The inflated matrix `[K, R B; C Rᵀ, D]`. -/
def inflate (K : Matrix (τ × P) (τ × P) α) (B : Matrix τ ρ α) (C : Matrix ρ τ α) (D : Matrix ρ ρ α) :
    Matrix ((τ × P) ⊕ ρ) ((τ × P) ⊕ ρ) α :=
  fromBlocks K (rep α τ P * B) (C * (rep α τ P)ᵀ) D

theorem inflate_gram (A : Matrix τ τ α) (B : Matrix τ ρ α) (C : Matrix ρ τ α) (D : Matrix ρ ρ α)
    (K : Matrix (τ × P) (τ × P) α) (lam : α)
    (h1 : A * Aᵀ + B * Bᵀ = lam • 1) (h2 : A * Cᵀ + B * Dᵀ = 0) (h3 : C * Cᵀ + D * Dᵀ = lam • 1)
    (hK : K * Kᵀ = lam • 1 + rep α τ P * (A * Aᵀ - lam • 1) * (rep α τ P)ᵀ)
    (hX : (K * rep α τ P - rep α τ P * A) * Cᵀ = 0)
    (hP : ((Fintype.card P : α) - 1) • (C * Cᵀ) = 0) :
    inflate K B C D * (inflate K B C D)ᵀ = lam • 1 := by
  set R := rep α τ P
  have eA : A * Aᵀ - lam • 1 = -(B * Bᵀ) := by rw [← h1]; abel
  have tr : K * R * Cᵀ + R * B * Dᵀ = 0 := by
    have : K * R * Cᵀ = R * A * Cᵀ := by
      have := hX; rw [Matrix.sub_mul] at this; exact sub_eq_zero.mp this
    rw [this, Matrix.mul_assoc R A, Matrix.mul_assoc R B, ← Matrix.mul_add, h2, Matrix.mul_zero]
  rw [inflate, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul,
    smul_zero]
  congr 1
  · rw [hK, eA]
    simp only [transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using tr
  · rw [smul_zero]
    have := congrArg Matrix.transpose tr
    simpa only [transpose_add, transpose_mul, transpose_transpose, transpose_zero,
      Matrix.mul_assoc] using this
  · simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᵀ R, repT_rep, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    have : (Fintype.card P : α) • (C * Cᵀ) = ((Fintype.card P : α) - 1) • (C * Cᵀ) + C * Cᵀ := by
      rw [sub_smul, one_smul]; abel
    rw [this, hP, zero_add, h3]

/-! ## Integer / `MH_m` version -/

variable {m : ℕ}

lemma modM_fromBlocks {α' β' γ δ : Type*} (A : Matrix α' γ ℤ) (B : Matrix α' δ ℤ) (C : Matrix β' γ ℤ)
    (D : Matrix β' δ ℤ) : modM m (fromBlocks A B C D) =
      fromBlocks (modM m A) (modM m B) (modM m C) (modM m D) := by
  ext (i | i) (j | j) <;> rfl

lemma modM_rep : modM m (rep ℤ τ P) = rep (ZMod m) τ P := rep_map _

lemma modM_inflate (K : Matrix (τ × P) (τ × P) ℤ) (B : Matrix τ ρ ℤ) (C : Matrix ρ τ ℤ)
    (D : Matrix ρ ρ ℤ) :
    modM m (inflate K B C D) = inflate (modM m K) (modM m B) (modM m C) (modM m D) := by
  rw [inflate, inflate, modM_fromBlocks, modM_mul, modM_mul, modM_transpose, modM_rep]

lemma isPM_inflate (K : Matrix (τ × P) (τ × P) ℤ) (B : Matrix τ ρ ℤ) (C : Matrix ρ τ ℤ)
    (D : Matrix ρ ρ ℤ) (hK : IsPM K) (hB : IsPM B) (hC : IsPM C) (hD : IsPM D) :
    IsPM (inflate K B C D) := by
  rintro (⟨i, x⟩ | i) (⟨j, y⟩ | j)
  · exact hK _ _
  · simp only [inflate, fromBlocks_apply₁₂]; rw [rep_mul_apply]; exact hB _ _
  · simp only [inflate, fromBlocks_apply₂₁]; rw [mul_repT_apply]; exact hC _ _
  · exact hD _ _

/-- Lemma 4 for `MH_m`: the seed `fromBlocks A B C D` is `MH_m` (order `s = |τ| + |ρ|`), the
patch is `±1`, the three local conditions hold mod `m`, and the new order is `≡ s (mod m)`. -/
theorem isMH_inflate (A : Matrix τ τ ℤ) (B : Matrix τ ρ ℤ) (C : Matrix ρ τ ℤ) (D : Matrix ρ ρ ℤ)
    (K : Matrix (τ × P) (τ × P) ℤ) (hH : IsMH m (fromBlocks A B C D)) (hK : IsPM K)
    (hKK : modM m K * (modM m K)ᵀ =
      ((Fintype.card τ + Fintype.card ρ : ℕ) : ZMod m) • 1 + rep (ZMod m) τ P *
        (modM m A * (modM m A)ᵀ - ((Fintype.card τ + Fintype.card ρ : ℕ) : ZMod m) • 1) *
        (rep (ZMod m) τ P)ᵀ)
    (hX : (modM m K * rep (ZMod m) τ P - rep (ZMod m) τ P * modM m A) * (modM m C)ᵀ = 0)
    (hP : ((Fintype.card P : ZMod m) - 1) • (modM m C * (modM m C)ᵀ) = 0)
    (hcard : ((Fintype.card τ * Fintype.card P + Fintype.card ρ : ℕ) : ZMod m) =
      ((Fintype.card τ + Fintype.card ρ : ℕ) : ZMod m)) :
    IsMH m (inflate K B C D) := by
  have hpm : IsPM (fromBlocks A B C D) := hH.pm
  refine ⟨isPM_inflate K B C D hK (fun i j => hpm (Sum.inl i) (Sum.inr j))
    (fun i j => hpm (Sum.inr i) (Sum.inl j)) (fun i j => hpm (Sum.inr i) (Sum.inr j)), ?_⟩
  have hg := hH.gram
  rw [modM_fromBlocks, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one,
    fromBlocks_smul, smul_zero] at hg
  have cardH : Fintype.card (τ ⊕ ρ) = Fintype.card τ + Fintype.card ρ := Fintype.card_sum
  rw [cardH] at hg
  obtain ⟨h1, h2, -, h3⟩ := Matrix.fromBlocks_inj.mp hg
  rw [modM_inflate, inflate_gram _ _ _ _ _ _ h1 h2 h3 hKK hX hP]
  congr 1
  rw [Fintype.card_sum, Fintype.card_prod, ← hcard]

/-! ## Binary sufficient conditions -/

/-- If `C` is `±1` and `|τ|` is even, every entry of `C Cᵀ` is even. -/
lemma even_ccT {κ : Type*} (C : Matrix κ τ ℤ) (hC : IsPM C) (ht : Even (Fintype.card τ)) (k l : κ) :
    Even ((C * Cᵀ) k l) := by
  rw [Matrix.mul_apply]
  have : ∀ j, (C k j * Cᵀ j l) = 1 - 2 * (if C k j * C l j = 1 then 0 else 1) := by
    intro j
    rcases hC k j with h | h <;> rcases hC l j with h' | h' <;> simp [h, h']
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
  rcases ht with ⟨r, hr⟩
  exact ⟨r - ∑ j, (if C k j * C l j = 1 then (0 : ℤ) else 1), by push_cast [hr]; ring⟩

/-- `(p - 1) C Cᵀ ≡ 0 (mod m)` when `C` is `±1`, `|τ|` even and `m ∣ 2 (p - 1)`. -/
lemma ccT_zero {κ : Type*} [Fintype κ] (C : Matrix κ τ ℤ) (hC : IsPM C)
    (ht : Even (Fintype.card τ)) (hm : (m : ℤ) ∣ 2 * ((Fintype.card P : ℤ) - 1)) :
    ((Fintype.card P : ZMod m) - 1) • (modM m C * (modM m C)ᵀ) = 0 := by
  rw [← modM_transpose, ← modM_mul]
  refine Matrix.ext fun k l => ?_
  obtain ⟨r, hr⟩ := even_ccT C hC ht k l
  simp only [Matrix.smul_apply, modM, map_apply, Int.coe_castRingHom, smul_eq_mul, zero_apply]
  rw [hr]
  have : (((Fintype.card P : ℤ) - 1) * (r + r) : ℤ) = 2 * ((Fintype.card P : ℤ) - 1) * r := by ring
  have h0 : (((2 * ((Fintype.card P : ℤ) - 1) * r : ℤ)) : ZMod m) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Dvd.dvd.mul_right hm r
  rw [← this] at h0; push_cast at h0 ⊢; exact h0

/-- Cross condition: if `X = K R - R A` satisfies `X = h • L` over ℤ with `m = 2h` and every row of
`L` has even sum, and `C` is `±1`, then `X Cᵀ ≡ 0 (mod m)`. -/
lemma cross_zero {κ ν : Type*} [Fintype ν] (X L : Matrix κ ν ℤ) (C : Matrix ρ ν ℤ) (hC : IsPM C)
    (h : ℤ) (hm : (m : ℤ) = 2 * h) (hXL : X = h • L) (hrow : ∀ i, Even (∑ j, L i j)) :
    modM m X * (modM m C)ᵀ = 0 := by
  rw [← modM_transpose, ← modM_mul]
  refine Matrix.ext fun i k => ?_
  simp only [modM, map_apply, Int.coe_castRingHom, zero_apply, hXL, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul, transpose_apply]
  have hev : Even (∑ j, L i j * C k j) := by
    have e : ∀ j, L i j * C k j = L i j - 2 * (L i j * (if C k j = 1 then 0 else 1)) := by
      intro j; rcases hC k j with h' | h' <;> simp [h']; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    obtain ⟨r, hr⟩ := hrow i
    exact ⟨r - ∑ j, L i j * (if C k j = 1 then 0 else 1), by rw [hr]; ring⟩
  obtain ⟨r, hr⟩ := hev
  have : (∑ j, h * L i j * C k j) = (m : ℤ) * r := by
    rw [hm]; simp only [mul_assoc, ← Finset.mul_sum, hr]; ring
  rw [this, Matrix.zero_apply]; push_cast; simp

end Hadamard256
