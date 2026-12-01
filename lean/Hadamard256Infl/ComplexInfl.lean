import Hadamard256Infl.ConfInfl
import Hadamard256Infl.RankFour

/-!
# Complex (fourth-root) inflation at modulus 128 (UNIVERSAL256_PROOF §5.4, Round 11)

Seed `U = C + iI` with `C = [[A, B], [Bᵀ, D]]` a symmetric conference matrix mod 128.  The patch is
a pair `(Kr, Ki)` of group-circulant integer patches (real and imaginary parts).  The inflated
matrix is `X + iY` with `X = inflate Kr B Bᵀ D` and `Y = inflate Ki 0 0 I` (as pairs of integer
matrices).  `complex_inflate_gram` (any commutative ring) gives `X Xᵀ + Y Yᵀ = λ I` and
`X Yᵀ - Y Xᵀ = 0` from the local conditions; `complex_inflate` combines it with the local checks,
the parity conditions and `complex_realify` to get `MH_256(2 s')`.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {α : Type*} [CommRing α]
variable {τ ρ P : Type*} [Fintype τ] [Fintype ρ] [Fintype P] [DecidableEq τ] [DecidableEq ρ]
  [DecidableEq P]

theorem complex_inflate_gram (A : Matrix τ τ α) (B : Matrix τ ρ α) (D : Matrix ρ ρ α)
    (Kr Ki : Matrix (τ × P) (τ × P) α) (lam : α)
    (hAs : Aᵀ = A) (hDs : Dᵀ = D)
    (h1 : A * Aᵀ + B * Bᵀ = (lam - 1) • 1) (h2 : A * B + B * D = 0)
    (h3 : Bᵀ * B + D * Dᵀ = (lam - 1) • 1)
    (hK1 : Kr * Krᵀ + Ki * Kiᵀ = lam • 1 + rep α τ P * (A * Aᵀ + 1 - lam • 1) * (rep α τ P)ᵀ)
    (hK2 : Kr * Kiᵀ - Ki * Krᵀ = 0)
    (hX1 : (Kr * rep α τ P - rep α τ P * A) * B = 0)
    (hX2 : (Ki * rep α τ P - rep α τ P) * B = 0)
    (hP : ((Fintype.card P : α) - 1) • (Bᵀ * B) = 0) :
    inflate Kr B Bᵀ D * (inflate Kr B Bᵀ D)ᵀ + inflate Ki 0 0 1 * (inflate Ki 0 0 1)ᵀ = lam • 1 ∧
    inflate Kr B Bᵀ D * (inflate Ki 0 0 1)ᵀ - inflate Ki 0 0 1 * (inflate Kr B Bᵀ D)ᵀ = 0 := by
  set R := rep α τ P
  have eA : A * Aᵀ + 1 - lam • 1 = -(B * Bᵀ) := by
    have : A * Aᵀ = (lam - 1) • 1 - B * Bᵀ := by rw [← h1]; abel
    rw [this, sub_smul, one_smul]; abel
  have trX : Kr * R * B = R * A * B := by
    have := hX1; rw [Matrix.sub_mul] at this; exact sub_eq_zero.mp this
  have trY : Ki * R * B = R * B := by
    have := hX2; rw [Matrix.sub_mul] at this; exact sub_eq_zero.mp this
  have hRB : (R * B)ᵀ = Bᵀ * Rᵀ := transpose_mul _ _
  have hBR : (Bᵀ * Rᵀ)ᵀ = R * B := by rw [transpose_mul, transpose_transpose, transpose_transpose]
  have TR : Kr * (rep α τ P * B) + rep α τ P * (B * D) = 0 := by
    rw [← Matrix.mul_assoc, trX, Matrix.mul_assoc (rep α τ P) A B, ← Matrix.mul_add, h2,
      Matrix.mul_zero]
  have trY' : Ki * (rep α τ P * B) = rep α τ P * B := by rw [← Matrix.mul_assoc, trY]
  have h3' : Bᵀ * B + D * D = (lam - 1) • 1 := by rw [← h3, hDs]
  constructor
  · simp only [inflate, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero,
      transpose_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      transpose_mul, transpose_transpose, hDs, Matrix.mul_assoc]
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · have e : Kr * Krᵀ + rep α τ P * (B * (Bᵀ * (rep α τ P)ᵀ)) + Ki * Kiᵀ =
          (Kr * Krᵀ + Ki * Kiᵀ) + rep α τ P * (B * Bᵀ) * (rep α τ P)ᵀ := by
        simp only [Matrix.mul_assoc]; abel
      rw [e, hK1, eA]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
    · exact TR
    · rw [smul_zero]
      have e := congrArg Matrix.transpose TR
      simpa only [transpose_add, transpose_mul, transpose_zero, hDs, Matrix.mul_assoc] using e
    · rw [← Matrix.mul_assoc (rep α τ P)ᵀ (rep α τ P) B, repT_rep, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
      have e : (Fintype.card P : α) • (Bᵀ * B) = ((Fintype.card P : α) - 1) • (Bᵀ * B) + Bᵀ * B := by
        rw [sub_smul, one_smul]; abel
      rw [e, hP, zero_add, h3', sub_smul, one_smul]; abel
  · simp only [inflate, fromBlocks_transpose, fromBlocks_multiply, transpose_zero,
      transpose_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      transpose_mul, transpose_transpose, hDs, Matrix.mul_assoc, Matrix.one_mul]
    rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← fromBlocks_zero]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [← sub_eq_add_neg]; exact hK2
    · rw [trY', add_neg_cancel]
    · have e := congrArg Matrix.transpose trY'
      simp only [transpose_mul, Matrix.mul_assoc] at e
      rw [e, add_neg_cancel]
    · exact add_neg_cancel D

/-! ## Integer / modular assembly -/

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem complex_inflate (A : Matrix τ τ ℤ) (B : Matrix τ ρ ℤ) (D : Matrix ρ ρ ℤ)
    (hH : IsConf 128 (fromBlocks A B Bᵀ D)) (kr ki : τ → τ → G → ℤ) (s : ℕ)
    (hxy : ∀ i j g, (kr i j g = 0 ∧ (ki i j g = 1 ∨ ki i j g = -1)) ∨
      (ki i j g = 0 ∧ (kr i j g = 1 ∨ kr i j g = -1)))
    (hre : ∀ i j u, ((∑ l, xcorr (kr i l) (kr j l) u + ∑ l, xcorr (ki i l) (ki j l) u : ℤ) : ZMod 128) =
      ((A * Aᵀ) i j : ZMod 128) + (if i = j then 1 else 0) - (if i = j then (s : ZMod 128) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 128) else 0))
    (him : ∀ i j u, ((∑ l, xcorr (kr i l) (ki j l) u - ∑ l, xcorr (ki i l) (kr j l) u : ℤ) : ZMod 128) = 0)
    (Lr Li : τ → τ → ℤ) (hLr : ∀ i j, ∑ z, kr i j z - A i j = 64 * Lr i j)
    (hLi : ∀ i j, ∑ z, ki i j z - (if i = j then 1 else 0) = 64 * Li i j)
    (hLrrow : ∀ i, Even (∑ j, Lr i j)) (hLirow : ∀ i, Even (∑ j, Li i j))
    (ht : Even (Fintype.card τ)) (hp : (128 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hs : Fintype.card τ + Fintype.card ρ = s)
    (hcard : ((Fintype.card τ * Fintype.card G + Fintype.card ρ : ℕ) : ZMod 128) = (s : ZMod 128)) :
    MHExists 256 (2 * (Fintype.card τ * Fintype.card G + Fintype.card ρ)) := by
  set X := inflate (cpatch kr) B Bᵀ D
  set Y := inflate (cpatch ki) (0 : Matrix τ ρ ℤ) 0 1
  have hsymH := hH.symm
  rw [fromBlocks_transpose, transpose_transpose] at hsymH
  obtain ⟨hAs, -, -, hDs⟩ := Matrix.fromBlocks_inj.mp hsymH
  have hBpm : IsPM B := fun i r => hH.off (Sum.inl i) (Sum.inr r) (by simp)
  have hBTpm : IsPM Bᵀ := fun r i => hH.off (Sum.inr r) (Sum.inl i) (by simp)
  have hg := hH.gram
  rw [modM_fromBlocks, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one,
    fromBlocks_smul, smul_zero, Fintype.card_sum, hs] at hg
  obtain ⟨h1, h2, -, h3⟩ := Matrix.fromBlocks_inj.mp hg
  have hAs' : (modM 128 A)ᵀ = modM 128 A := by rw [← modM_transpose, hAs]
  have hDs' : (modM 128 D)ᵀ = modM 128 D := by rw [← modM_transpose, hDs]
  rw [hDs'] at h2
  have hB2 : (modM 128 Bᵀ)ᵀ = modM 128 B := rfl
  rw [hB2] at h2 h3
  -- local Gram conditions as matrix identities over ZMod 128
  have gramr : ∀ (k1 k2 : τ → τ → G → ℤ) i j x y,
      (modM 128 (cpatch k1) * (modM 128 (cpatch k2))ᵀ) (i, x) (j, y) =
        ((∑ l, xcorr (k1 i l) (k2 j l) (x - y) : ℤ) : ZMod 128) := by
    intro k1 k2 i j x y
    rw [← modM_transpose, ← modM_mul]
    simp only [modM, map_apply, Int.coe_castRingHom]
    congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [cpatch, of_apply, transpose_apply, xcorr]
    exact Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun z => by
      simp only [Equiv.subLeft_apply]; congr 2 <;> abel_nf)
  have hK1 : modM 128 (cpatch kr) * (modM 128 (cpatch kr))ᵀ +
      modM 128 (cpatch ki) * (modM 128 (cpatch ki))ᵀ =
      (s : ZMod 128) • 1 + rep (ZMod 128) τ G * (modM 128 A * (modM 128 A)ᵀ + 1 - (s : ZMod 128) • 1) *
        (rep (ZMod 128) τ G)ᵀ := by
    refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    rw [Matrix.add_apply, gramr, gramr, Matrix.add_apply, rep_mid_apply, ← Int.cast_add,
      hre i j (x - y)]
    rw [← modM_transpose, ← modM_mul]
    simp only [modM, map_apply, Int.coe_castRingHom, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hxy : x = y
      · subst hxy; simp
      · have : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, this]
    · simp [hij]
  have hK2 : modM 128 (cpatch kr) * (modM 128 (cpatch ki))ᵀ -
      modM 128 (cpatch ki) * (modM 128 (cpatch kr))ᵀ = 0 := by
    refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    rw [Matrix.sub_apply, gramr, gramr, ← Int.cast_sub, him i j (x - y)]; rfl
  have crossr : (modM 128 (cpatch kr) * rep (ZMod 128) τ G - rep (ZMod 128) τ G * modM 128 A) *
      modM 128 B = 0 := by
    have hX : modM 128 (cpatch kr) * rep (ZMod 128) τ G - rep (ZMod 128) τ G * modM 128 A =
        modM 128 (cpatch kr * rep ℤ τ G - rep ℤ τ G * A) := by
      rw [show modM 128 (cpatch kr * rep ℤ τ G - rep ℤ τ G * A) =
          modM 128 (cpatch kr * rep ℤ τ G) - modM 128 (rep ℤ τ G * A) from
        Matrix.map_sub _ (fun a b => map_sub _ a b) _ _, modM_mul, modM_mul, modM_rep]
    rw [hX, ← hB2, ← modM_transpose]
    apply cross_zero _ (of fun (a : τ × G) j => Lr a.1 j) Bᵀ hBTpm 64 (by norm_num)
    · refine Matrix.ext fun ⟨i, x⟩ j => ?_
      rw [Matrix.sub_apply, cpatch_rep_apply, rep_mul_apply, hLr]; simp
    · rintro ⟨i, x⟩; exact hLrrow i
  have crossi : (modM 128 (cpatch ki) * rep (ZMod 128) τ G - rep (ZMod 128) τ G) * modM 128 B = 0 := by
    have hX : modM 128 (cpatch ki) * rep (ZMod 128) τ G - rep (ZMod 128) τ G =
        modM 128 (cpatch ki * rep ℤ τ G - rep ℤ τ G) := by
      rw [show modM 128 (cpatch ki * rep ℤ τ G - rep ℤ τ G) =
          modM 128 (cpatch ki * rep ℤ τ G) - modM 128 (rep ℤ τ G) from
        Matrix.map_sub _ (fun a b => map_sub _ a b) _ _, modM_mul, modM_rep]
    rw [hX, ← hB2, ← modM_transpose]
    apply cross_zero _ (of fun (a : τ × G) j => Li a.1 j) Bᵀ hBTpm 64 (by norm_num)
    · refine Matrix.ext fun ⟨i, x⟩ j => ?_
      rw [Matrix.sub_apply, cpatch_rep_apply]
      have := hLi i j
      simp only [rep, of_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
      rw [this]
    · rintro ⟨i, x⟩; exact hLirow i
  have hP : ((Fintype.card G : ZMod 128) - 1) • ((modM 128 B)ᵀ * modM 128 B) = 0 := by
    rw [← hB2]; exact ccT_zero Bᵀ hBTpm ht hp
  obtain ⟨g1, g2⟩ := complex_inflate_gram (modM 128 A) (modM 128 B) (modM 128 D)
    (modM 128 (cpatch kr)) (modM 128 (cpatch ki)) (s : ZMod 128) hAs' hDs'
    h1 h2 h3 hK1 hK2 crossr crossi hP
  -- back to integers
  have hXm : modM 128 X = inflate (modM 128 (cpatch kr)) (modM 128 B) (modM 128 B)ᵀ (modM 128 D) := by
    rw [modM_inflate]; rfl
  have hYm : modM 128 Y = inflate (modM 128 (cpatch ki)) 0 0 1 := by
    rw [modM_inflate]; congr 1 <;> ext <;> simp [modM, Matrix.one_apply] <;> split_ifs <;> simp
  have hcardN : ((Fintype.card ((τ × G) ⊕ ρ) : ℕ) : ZMod 128) = (s : ZMod 128) := by
    rw [Fintype.card_sum, Fintype.card_prod, hcard]
  have hmain := complex_realify X Y ?_ ?_ ?_
  · have := mhExists_of_isMH hmain
    simpa [Fintype.card_sum, Fintype.card_prod, two_mul] using this
  · rintro (⟨i, x⟩ | r) (⟨j, y⟩ | r')
    · simpa [X, Y, inflate, cpatch] using hxy i j (x - y)
    · right; refine ⟨by simp [Y, inflate], ?_⟩
      simp only [X, inflate, fromBlocks_apply₁₂]; rw [rep_mul_apply]; exact hBpm _ _
    · right; refine ⟨by simp [Y, inflate], ?_⟩
      simp only [X, inflate, fromBlocks_apply₂₁]; rw [mul_repT_apply]; exact hBTpm _ _
    · by_cases hrr : r = r'
      · subst hrr; left
        exact ⟨by simpa [X, inflate] using hH.diag (Sum.inr r), by simp [Y, inflate]⟩
      · right
        exact ⟨by simp [Y, inflate, Matrix.one_apply, hrr],
          by simpa [X, inflate] using hH.off (Sum.inr r) (Sum.inr r') (by simpa using hrr)⟩
  · intro i j
    apply (ZMod.intCast_eq_intCast_iff _ _ 128).mp
    have := congrFun (congrFun g1 i) j
    rw [← hXm, ← hYm, ← modM_transpose, ← modM_transpose, ← modM_mul, ← modM_mul,
      ← Matrix.map_add _ (fun a b => map_add _ a b)] at this
    simp only [modM, map_apply, Int.coe_castRingHom, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at this
    rw [this, ← hcardN]; split_ifs <;> simp
  · intro i j
    apply (ZMod.intCast_eq_intCast_iff _ _ 128).mp
    have := congrFun (congrFun g2 i) j
    rw [← hXm, ← hYm, ← modM_transpose, ← modM_transpose, ← modM_mul, ← modM_mul,
      ← Matrix.map_sub _ (fun a b => map_sub _ a b)] at this
    simp only [modM, map_apply, Int.coe_castRingHom, Matrix.zero_apply] at this
    rw [this]; simp

end Hadamard256
