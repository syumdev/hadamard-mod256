import Two.InflSteps
import Hadamard256Infl.ComplexInfl

/-!
# Two-sided conference and complex inflation

* Conference realification `[[C+I, C-I], [C-I, -C-I]]` of a *symmetric* `C` is itself symmetric,
  so it is two-sided as soon as it is row-`MH` (`conf_to_mh2`, `conf_mhExists2`).
* Complex inflation: the realification of `U = X + iY` transposes to the realification of
  `(Xᵀ, Yᵀ)`, the conjugate transpose `U*` (up to the sign of `i`, absorbed by the layout).  With
  `D = Dᵀ` the transposed parts are again complex inflations with the transposed block words
  `kT kr`, `kT ki` (`realC_transpose`).  `complex_inflate2` needs the local conditions for
  `(kT kr, kT ki)` (new finite checks) and even column sums of `Lr`, `Li`.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

section conf
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conf_to_mh2 {C : Matrix ι ι ℤ} (h : IsConf 128 C) :
    IsMH2 256 (fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) := by
  have h1 := conf_to_mh h
  have hs : (fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)ᵀ =
      fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1) := by
    rw [fromBlocks_transpose]
    simp only [transpose_add, transpose_sub, transpose_neg, transpose_one, h.symm]
  exact ⟨h1, by rw [hs]; exact h1⟩

theorem conf_mhExists2 {C : Matrix ι ι ℤ} (h : IsConf 128 C) : MH2Exists 256 (2 * Fintype.card ι) := by
  have := mh2Exists_of_isMH2 (conf_to_mh2 h)
  simpa [Fintype.card_sum, two_mul] using this

end conf

section cx
variable {τ ρ : Type*} [Fintype τ] [Fintype ρ] [DecidableEq τ] [DecidableEq ρ]
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The realification `[[X - Y, X + Y], [X + Y, Y - X]]`. -/
def realC {κ : Type*} (X Y : Matrix κ κ ℤ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ :=
  fromBlocks (X - Y) (X + Y) (X + Y) (Y - X)

lemma realC_transpose {κ : Type*} (X Y : Matrix κ κ ℤ) : (realC X Y)ᵀ = realC Xᵀ Yᵀ := by
  simp only [realC, fromBlocks_transpose, transpose_add, transpose_sub]

lemma realC_def {κ : Type*} (X Y : Matrix κ κ ℤ) :
    realC X Y = fromBlocks (X - Y) (X + Y) (X + Y) (Y - X) := rfl

theorem complex_inflate_isMH (A : Matrix τ τ ℤ) (B : Matrix τ ρ ℤ) (D : Matrix ρ ρ ℤ)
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
    IsMH 256 (realC (inflate (cpatch kr) B Bᵀ D) (inflate (cpatch ki) (0 : Matrix τ ρ ℤ) 0 1)) := by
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
  rw [realC_def]
  refine complex_realify X Y ?_ ?_ ?_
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


theorem complex_inflate2 (A : Matrix τ τ ℤ) (B : Matrix τ ρ ℤ) (D : Matrix ρ ρ ℤ)
    (hH : IsConf 128 (fromBlocks A B Bᵀ D)) (kr ki : τ → τ → G → ℤ) (s : ℕ)
    (hxy : ∀ i j g, (kr i j g = 0 ∧ (ki i j g = 1 ∨ ki i j g = -1)) ∨
      (ki i j g = 0 ∧ (kr i j g = 1 ∨ kr i j g = -1)))
    (hre : ∀ i j u, ((∑ l, xcorr (kr i l) (kr j l) u + ∑ l, xcorr (ki i l) (ki j l) u : ℤ) : ZMod 128) =
      ((A * Aᵀ) i j : ZMod 128) + (if i = j then 1 else 0) - (if i = j then (s : ZMod 128) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 128) else 0))
    (him : ∀ i j u, ((∑ l, xcorr (kr i l) (ki j l) u - ∑ l, xcorr (ki i l) (kr j l) u : ℤ) : ZMod 128) = 0)
    (hreT : ∀ i j u, ((∑ l, xcorr (kT kr i l) (kT kr j l) u + ∑ l, xcorr (kT ki i l) (kT ki j l) u : ℤ) : ZMod 128) =
      ((A * Aᵀ) i j : ZMod 128) + (if i = j then 1 else 0) - (if i = j then (s : ZMod 128) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 128) else 0))
    (himT : ∀ i j u, ((∑ l, xcorr (kT kr i l) (kT ki j l) u - ∑ l, xcorr (kT ki i l) (kT kr j l) u : ℤ) : ZMod 128) = 0)
    (Lr Li : τ → τ → ℤ) (hLr : ∀ i j, ∑ z, kr i j z - A i j = 64 * Lr i j)
    (hLi : ∀ i j, ∑ z, ki i j z - (if i = j then 1 else 0) = 64 * Li i j)
    (hLrrow : ∀ i, Even (∑ j, Lr i j)) (hLirow : ∀ i, Even (∑ j, Li i j))
    (hLrcol : ∀ j, Even (∑ i, Lr i j)) (hLicol : ∀ j, Even (∑ i, Li i j))
    (ht : Even (Fintype.card τ)) (hp : (128 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hs : Fintype.card τ + Fintype.card ρ = s)
    (hcard : ((Fintype.card τ * Fintype.card G + Fintype.card ρ : ℕ) : ZMod 128) = (s : ZMod 128)) :
    MH2Exists 256 (2 * (Fintype.card τ * Fintype.card G + Fintype.card ρ)) := by
  have hsymH := hH.symm
  rw [fromBlocks_transpose, transpose_transpose] at hsymH
  obtain ⟨hAs, -, -, hDs⟩ := Matrix.fromBlocks_inj.mp hsymH
  have hrow := complex_inflate_isMH A B D hH kr ki s hxy hre him Lr Li hLr hLi hLrrow hLirow ht hp hs hcard
  have hsumneg : ∀ (f : G → ℤ), ∑ z, f (-z) = ∑ z, f z :=
    fun f => Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)
  have hcol := complex_inflate_isMH A B D hH (kT kr) (kT ki) s (fun i j g => hxy j i (-g)) hreT himT
    (fun i j => Lr j i) (fun i j => Li j i)
    (fun i j => by
      have := hLr j i
      simp only [kT]; rw [hsumneg (kr j i)]
      have hA : A i j = A j i := by
        have := congrFun (congrFun hAs j) i; rw [transpose_apply] at this; exact this
      rw [hA]; exact this)
    (fun i j => by
      have := hLi j i
      simp only [kT]; rw [hsumneg (ki j i)]
      have hij : (if i = j then (1 : ℤ) else 0) = if j = i then 1 else 0 := by
        by_cases h : i = j <;> simp [h, eq_comm]
      rw [hij]; exact this)
    hLrcol hLicol ht hp hs hcard
  have hT : (realC (inflate (cpatch kr) B Bᵀ D) (inflate (cpatch ki) (0 : Matrix τ ρ ℤ) 0 1))ᵀ =
      realC (inflate (cpatch (kT kr)) B Bᵀ D) (inflate (cpatch (kT ki)) (0 : Matrix τ ρ ℤ) 0 1) := by
    rw [realC_transpose, inflate_transpose, inflate_transpose, cpatch_transpose, cpatch_transpose,
      transpose_transpose, hDs, transpose_zero, transpose_zero, transpose_one]
  have := mh2Exists_of_isMH2 ⟨hrow, by rw [hT]; exact hcol⟩
  simpa [realC, Fintype.card_sum, Fintype.card_prod, two_mul] using this

end cx

end Hadamard256
