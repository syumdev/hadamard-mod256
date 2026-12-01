import Two.InflCore
import Two.Patch
import Hadamard256Infl.Steps
import Hadamard256Infl.RankTwo

/-!
# Two-sided inflation steps

* rank 4 (`patch4`): `(patch4 w)ᵀ = patch4 (wT w)`, the combined autocorrelation is unchanged and
  the word sums become `(1, -1, -1, -1)`, which is exactly the block row-sum pattern of
  `cornerA4ᵀ` (`KR_col4`).  `rank4_isMH_gen` is the rank-4 step for an arbitrary corner `A` with
  `A Aᵀ ≡ 4 I` and `K R ≡ R A`; the row side uses `A = cornerA4`, the column side `A = cornerA4ᵀ`.
* rank 2 (`patch2`): the same with `wT2 w = (w₀ ∘ neg, -w₁)` and `A2ᵀ`.
* group-circulant patches: `(cpatch k)ᵀ = cpatch (kT k)` with `kT k i j z = k j i (-z)`.  The
  column side needs the local shift conditions for `kT k` against `Aᵀ` (a new finite check) and
  even *column* sums of `L` (the row-sum identity transfers: `Lᵀ` works for `kT k`).
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ### Rank 4 -/

theorem rank4_isMH_gen (A : Matrix (Fin 4) (Fin 4) ℤ)
    (hA : modM 256 A * (modM 256 A)ᵀ = (4 : ZMod 256) • 1)
    (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corrW w u : ℤ) : ZMod 256) = if u = 0 then 4 else 4 - (s : ZMod 256))
    (hKR : modM 256 (patch4 w) * rep (ZMod 256) (Fin 4) G = rep (ZMod 256) (Fin 4) G * modM 256 A)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((4 * Fintype.card G + (s - 4) : ℕ) : ZMod 256) = ((4 + (s - 4) : ℕ) : ZMod 256))
    (hs : 4 ≤ s)
    (B : Matrix (Fin 4) (Fin (s - 4)) ℤ) (C : Matrix (Fin (s - 4)) (Fin 4) ℤ) (D : Matrix (Fin (s - 4)) (Fin (s - 4)) ℤ)
    (hH : IsMH 256 (fromBlocks A B C D : Matrix (Fin 4 ⊕ Fin (s - 4)) (Fin 4 ⊕ Fin (s - 4)) ℤ)) :
    IsMH 256 (inflate (patch4 w) B C D) := by
  have hsN : ((Fintype.card (Fin 4) + Fintype.card (Fin (s - 4)) : ℕ) : ZMod 256) = (s : ZMod 256) := by
    simp only [Fintype.card_fin]; congr 1; omega
  apply isMH_inflate A B C D (patch4 w) hH (patch4_pm w hw)
  · rw [hsN, modM_patch4]
    refine Matrix.ext fun ⟨p, x⟩ ⟨q, y⟩ => ?_
    rw [gs_gram_gen (circulant fun z => (w 0 z : ZMod 256)) (circulant fun z => (w 1 z : ZMod 256))
      (circulant fun z => (w 2 z : ZMod 256)) (circulant fun z => (w 3 z : ZMod 256))
      (rev (ZMod 256) G) _ rev_mul_rev rev_transpose (circ_mul_rev _) (circ_mul_rev _)
      (circ_mul_rev _) (circ_mul_rev _) (circ_set_comm _ _ _ _) rfl]
    simp only [Matrix.add_apply]
    rw [rep_mid_apply, hA]
    simp only [circ_mul_circT_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul]
    have hc := hcorr (x - y)
    simp only [corrW, xcorr, Fin.sum_univ_four] at hc
    push_cast at hc
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true, true_and, xcorr]
      rw [hc]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, this]
    · simp [hpq]
  · rw [hKR, sub_self, Matrix.zero_mul]
  · exact ccT_zero C (fun i j => hH.pm (Sum.inr i) (Sum.inl j)) (by decide) hp
  · simpa [Fintype.card_fin] using hcard

lemma KR_row4 (w : Fin 4 → G → ℤ) (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1) :
    modM 256 (patch4 w) * rep (ZMod 256) (Fin 4) G = rep (ZMod 256) (Fin 4) G * modM 256 cornerA4 := by
  refine Matrix.ext fun ⟨p, x⟩ q => ?_
  rw [mul_rep_apply, rep_mul_apply]
  simp only [modM, map_apply, Int.coe_castRingHom]
  rw [← Int.cast_sum, rowsum_patch4]
  have h1 := hsum (widx p q)
  push_cast at h1 ⊢
  rw [h1, mul_one]

lemma cornerA4_col_pattern : ∀ p q : Fin 4,
    cornerA4 p q * (if widx p q = 0 then 1 else -1) = cornerA4ᵀ p q := by
  intro p q; fin_cases p <;> fin_cases q <;> rfl

lemma KR_col4 (w : Fin 4 → G → ℤ) (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1) :
    modM 256 (patch4 (wT w)) * rep (ZMod 256) (Fin 4) G =
      rep (ZMod 256) (Fin 4) G * modM 256 cornerA4ᵀ := by
  refine Matrix.ext fun ⟨p, x⟩ q => ?_
  rw [mul_rep_apply, rep_mul_apply]
  simp only [modM, map_apply, Int.coe_castRingHom]
  rw [← Int.cast_sum, rowsum_patch4, sum_wT, ← cornerA4_col_pattern p q]
  have h1 := hsum (widx p q)
  have h0 := hsum 0
  split_ifs with h
  · rw [h] at h1; push_cast at h0 ⊢; rw [h0]; try simp
  · push_cast at h1 ⊢; rw [h1]; try simp

theorem rank4_isMH2 (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corrW w u : ℤ) : ZMod 256) = if u = 0 then 4 else 4 - (s : ZMod 256))
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((4 * Fintype.card G + (s - 4) : ℕ) : ZMod 256) = ((4 + (s - 4) : ℕ) : ZMod 256))
    (hs : 4 ≤ s)
    (B : Matrix (Fin 4) (Fin (s - 4)) ℤ) (C : Matrix (Fin (s - 4)) (Fin 4) ℤ) (D : Matrix (Fin (s - 4)) (Fin (s - 4)) ℤ)
    (hH : IsMH2 256 (fromBlocks cornerA4 B C D : Matrix (Fin 4 ⊕ Fin (s - 4)) (Fin 4 ⊕ Fin (s - 4)) ℤ)) :
    IsMH2 256 (inflate (patch4 w) B C D) := by
  refine ⟨rank4_isMH_gen cornerA4 (by rw [← modM_transpose, ← modM_mul]; decide) w hw s hcorr
    (KR_row4 w hsum) hp hcard hs B C D hH.1, ?_⟩
  rw [inflate_transpose, patch4_transpose]
  have h2 := hH.2
  rw [fromBlocks_transpose] at h2
  exact rank4_isMH_gen cornerA4ᵀ (by rw [← modM_transpose, ← modM_mul]; decide) (wT w) (wT_pm w hw) s
    (fun u => by rw [corrW_wT]; exact hcorr u) (KR_col4 w hsum) hp hcard hs Cᵀ Bᵀ Dᵀ h2

theorem rank4_step2 (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corrW w u : ℤ) : ZMod 256) = if u = 0 then 4 else 4 - (s : ZMod 256))
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((4 * Fintype.card G + (s - 4) : ℕ) : ZMod 256) = ((4 + (s - 4) : ℕ) : ZMod 256))
    (hs : 4 ≤ s)
    (hseed : ∃ B C D, IsMH2 256 (fromBlocks cornerA4 B C D : Matrix (Fin 4 ⊕ Fin (s - 4)) (Fin 4 ⊕ Fin (s - 4)) ℤ)) :
    MH2Exists 256 (4 * Fintype.card G + (s - 4)) := by
  obtain ⟨B, C, D, hH⟩ := hseed
  have := mh2Exists_of_isMH2 (rank4_isMH2 w hw s hcorr hsum hp hcard hs B C D hH)
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm] using this

theorem rank4_of_hadamard2 (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corrW w u : ℤ) : ZMod 256) = if u = 0 then 4 else 4 - (s : ZMod 256))
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((4 * Fintype.card G + (s - 4) : ℕ) : ZMod 256) = ((4 + (s - 4) : ℕ) : ZMod 256))
    (hs : 4 ≤ s) (H : Matrix (Fin s) (Fin s) ℤ) (hpm : IsPM H) (hex : H * Hᵀ = (s : ℤ) • 1) :
    MH2Exists 256 (4 * Fintype.card G + (s - 4)) :=
  rank4_step2 w hw s hcorr hsum hp hcard hs (exact_corner4_2 H hpm hex hs)

/-! ### Rank 2 -/

/-- Words of the transposed rank-2 patch. -/
def wT2 (w : Fin 2 → G → ℤ) : Fin 2 → G → ℤ := fun k z => if k = 0 then w 0 (-z) else -w 1 z

theorem patch2_transpose (w : Fin 2 → G → ℤ) : (patch2 w)ᵀ = patch2 (wT2 w) := by
  ext ⟨p, x⟩ ⟨q, y⟩
  rw [transpose_apply, patch2_apply, patch2_apply]
  fin_cases p <;> fin_cases q <;> simp [wT2, neg_sub, add_comm]

lemma wT2_pm (w : Fin 2 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) :
    ∀ k z, wT2 w k z = 1 ∨ wT2 w k z = -1 := by
  intro k z; unfold wT2; split_ifs
  · exact hw _ _
  · exact pm_neg (hw _ _)

lemma corr2_wT2 (w : Fin 2 → G → ℤ) (u : G) : corr2 (wT2 w) u = corr2 w u := by
  simp only [corr2, Fin.sum_univ_two, xcorr, wT2, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    neg_mul_neg, one_ne_zero]
  congr 1
  exact Fintype.sum_equiv (Equiv.subLeft (-u)) _ _ (fun z => by
    simp only [Equiv.subLeft_apply]; rw [mul_comm]; congr 2 <;> abel)

theorem rank2_isMH_gen (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : modM 256 A * (modM 256 A)ᵀ = (2 : ZMod 256) • 1)
    (w : Fin 2 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corr2 w u : ℤ) : ZMod 256) = if u = 0 then 2 else 2 - (s : ZMod 256))
    (hKR : modM 256 (patch2 w) * rep (ZMod 256) (Fin 2) G = rep (ZMod 256) (Fin 2) G * modM 256 A)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((2 * Fintype.card G + (s - 2) : ℕ) : ZMod 256) = ((2 + (s - 2) : ℕ) : ZMod 256))
    (hs : 2 ≤ s)
    (B : Matrix (Fin 2) (Fin (s - 2)) ℤ) (C : Matrix (Fin (s - 2)) (Fin 2) ℤ) (D : Matrix (Fin (s - 2)) (Fin (s - 2)) ℤ)
    (hH : IsMH 256 (fromBlocks A B C D : Matrix (Fin 2 ⊕ Fin (s - 2)) (Fin 2 ⊕ Fin (s - 2)) ℤ)) :
    IsMH 256 (inflate (patch2 w) B C D) := by
  have hsN : ((Fintype.card (Fin 2) + Fintype.card (Fin (s - 2)) : ℕ) : ZMod 256) = (s : ZMod 256) := by
    simp only [Fintype.card_fin]; congr 1; omega
  apply isMH_inflate A B C D (patch2 w) hH (patch2_pm w hw)
  · rw [hsN, modM_patch2]
    refine Matrix.ext fun ⟨p, x⟩ ⟨q, y⟩ => ?_
    have hc0 : (circulant fun _ : G => (0 : ZMod 256)) = 0 := by
      ext i j; simp [circulant_apply]
    have hg := gs_gram_gen (circulant fun z => (w 0 z : ZMod 256))
      (circulant fun z => (w 1 z : ZMod 256))
      (circulant fun _ => (0 : ZMod 256)) (circulant fun _ => (0 : ZMod 256))
      (rev (ZMod 256) G) _ rev_mul_rev rev_transpose (circ_mul_rev _) (circ_mul_rev _)
      (circ_mul_rev _) (circ_mul_rev _) (circ_set_comm _ _ _ _) rfl (emb2 p) (emb2 q) x y
    rw [hc0] at hg
    rw [arr2_gram_apply, hg]
    simp only [Matrix.add_apply]
    rw [rep_mid_apply, hA]
    simp only [circ_mul_circT_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul, Matrix.zero_mul, Matrix.zero_apply, add_zero]
    have hemb : (emb2 p = emb2 q) ↔ p = q := by
      fin_cases p <;> fin_cases q <;> decide
    have hc := hcorr (x - y)
    simp only [corr2, xcorr, Fin.sum_univ_two] at hc
    push_cast at hc
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true, true_and, xcorr]
      rw [hc]
      by_cases hxy : x = y
      · subst hxy; simp
      · have : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, this]
    · have : ¬ emb2 p = emb2 q := fun h => hpq (hemb.mp h)
      simp [hpq, this]
  · rw [hKR, sub_self, Matrix.zero_mul]
  · exact ccT_zero C (fun i j => hH.pm (Sum.inr i) (Sum.inl j)) (by decide) hp
  · simpa [Fintype.card_fin] using hcard

lemma KR_row2 (w : Fin 2 → G → ℤ) (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1) :
    modM 256 (patch2 w) * rep (ZMod 256) (Fin 2) G = rep (ZMod 256) (Fin 2) G * modM 256 A2 := by
  refine Matrix.ext fun ⟨p, x⟩ q => ?_
  rw [mul_rep_apply, rep_mul_apply]
  simp only [modM, map_apply, Int.coe_castRingHom]
  rw [← Int.cast_sum, rowsum_patch2]
  have h1 := hsum (if p = q then 0 else 1)
  push_cast at h1 ⊢
  rw [h1, mul_one]

lemma A2_col_pattern : ∀ p q : Fin 2, A2 p q * (if p = q then 1 else -1) = A2ᵀ p q := by
  intro p q; fin_cases p <;> fin_cases q <;> rfl

lemma KR_col2 (w : Fin 2 → G → ℤ) (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1) :
    modM 256 (patch2 (wT2 w)) * rep (ZMod 256) (Fin 2) G = rep (ZMod 256) (Fin 2) G * modM 256 A2ᵀ := by
  refine Matrix.ext fun ⟨p, x⟩ q => ?_
  rw [mul_rep_apply, rep_mul_apply]
  simp only [modM, map_apply, Int.coe_castRingHom]
  rw [← Int.cast_sum, rowsum_patch2, ← A2_col_pattern p q]
  have h0 := hsum 0
  have h1 := hsum 1
  by_cases hpq : p = q
  · simp only [hpq, if_true, wT2]
    have : ∑ z, w 0 (-z) = ∑ z, w 0 z := Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)
    rw [this]; push_cast at h0 ⊢; rw [h0]; try simp
  · simp only [hpq, if_false, wT2, one_ne_zero, Finset.sum_neg_distrib]
    push_cast at h1 ⊢; rw [h1]; try simp

theorem rank2_step2 (w : Fin 2 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corr2 w u : ℤ) : ZMod 256) = if u = 0 then 2 else 2 - (s : ZMod 256))
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((2 * Fintype.card G + (s - 2) : ℕ) : ZMod 256) = ((2 + (s - 2) : ℕ) : ZMod 256))
    (hs : 2 ≤ s)
    (hseed : ∃ B C D, IsMH2 256 (fromBlocks A2 B C D : Matrix (Fin 2 ⊕ Fin (s - 2)) (Fin 2 ⊕ Fin (s - 2)) ℤ)) :
    MH2Exists 256 (2 * Fintype.card G + (s - 2)) := by
  obtain ⟨B, C, D, hH⟩ := hseed
  have hmain : IsMH2 256 (inflate (patch2 w) B C D) := by
    refine ⟨rank2_isMH_gen A2 (by rw [← modM_transpose, ← modM_mul]; decide) w hw s hcorr
      (KR_row2 w hsum) hp hcard hs B C D hH.1, ?_⟩
    rw [inflate_transpose, patch2_transpose]
    have h2 := hH.2
    rw [fromBlocks_transpose] at h2
    exact rank2_isMH_gen A2ᵀ (by rw [← modM_transpose, ← modM_mul]; decide) (wT2 w) (wT2_pm w hw) s
      (fun u => by rw [corr2_wT2]; exact hcorr u) (KR_col2 w hsum) hp hcard hs Cᵀ Bᵀ Dᵀ h2
  have := mh2Exists_of_isMH2 hmain
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm] using this

/-! ### Group-circulant patches -/

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- Block words of the transposed group-circulant patch. -/
def kT (k : τ → τ → G → ℤ) : τ → τ → G → ℤ := fun i j z => k j i (-z)

lemma cpatch_transpose (k : τ → τ → G → ℤ) : (cpatch k)ᵀ = cpatch (kT k) := by
  ext ⟨i, x⟩ ⟨j, y⟩; simp [cpatch, kT, neg_sub]

lemma kT_dk {m t : ℕ} (ws : Fin m → G → ℤ) (c : Fin t → Fin t → ℤ) (σ : Fin t → Fin t → Fin m) :
    kT (dk ws c σ) = dk (fun a z => ws a (-z)) (fun i j => c j i) (fun i j => σ j i) := rfl

theorem cpatch_isMH2 {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (A : Matrix τ τ ℤ) (k : τ → τ → G → ℤ) (s : ℕ)
    (hk : ∀ i j z, k i j z = 1 ∨ k i j z = -1)
    (hloc : ∀ i j u, ((∑ l, xcorr (k i l) (k j l) u : ℤ) : ZMod 256) =
      ((A * Aᵀ) i j : ZMod 256) - (if i = j then (s : ZMod 256) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 256) else 0))
    (hlocT : ∀ i j u, ((∑ l, xcorr (kT k i l) (kT k j l) u : ℤ) : ZMod 256) =
      ((Aᵀ * Aᵀᵀ) i j : ZMod 256) - (if i = j then (s : ZMod 256) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 256) else 0))
    (L : τ → τ → ℤ) (hL : ∀ i j, ∑ z, k i j z - A i j = 128 * L i j)
    (hLrow : ∀ i, Even (∑ j, L i j)) (hLcol : ∀ j, Even (∑ i, L i j))
    (ht : Even (Fintype.card τ)) (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hs : Fintype.card τ + Fintype.card ρ = s)
    (hcard : ((Fintype.card τ * Fintype.card G + Fintype.card ρ : ℕ) : ZMod 256) = (s : ZMod 256))
    (B : Matrix τ ρ ℤ) (C : Matrix ρ τ ℤ) (D : Matrix ρ ρ ℤ)
    (hH : IsMH2 256 (fromBlocks A B C D : Matrix (τ ⊕ ρ) (τ ⊕ ρ) ℤ)) :
    IsMH2 256 (inflate (cpatch k) B C D) := by
  refine ⟨cpatch_isMH A k s hk hloc L hL hLrow ht hp hs hcard B C D hH.1, ?_⟩
  rw [inflate_transpose, cpatch_transpose]
  have h2 := hH.2
  rw [fromBlocks_transpose] at h2
  refine cpatch_isMH Aᵀ (kT k) s (fun i j z => hk _ _ _) hlocT (fun i j => L j i) (fun i j => ?_)
    hLcol ht hp hs hcard Cᵀ Bᵀ Dᵀ h2
  rw [transpose_apply, ← hL j i]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)

theorem cpatch_step2 {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (A : Matrix τ τ ℤ) (k : τ → τ → G → ℤ) (s : ℕ)
    (hk : ∀ i j z, k i j z = 1 ∨ k i j z = -1)
    (hloc : ∀ i j u, ((∑ l, xcorr (k i l) (k j l) u : ℤ) : ZMod 256) =
      ((A * Aᵀ) i j : ZMod 256) - (if i = j then (s : ZMod 256) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 256) else 0))
    (hlocT : ∀ i j u, ((∑ l, xcorr (kT k i l) (kT k j l) u : ℤ) : ZMod 256) =
      ((Aᵀ * Aᵀᵀ) i j : ZMod 256) - (if i = j then (s : ZMod 256) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 256) else 0))
    (L : τ → τ → ℤ) (hL : ∀ i j, ∑ z, k i j z - A i j = 128 * L i j)
    (hLrow : ∀ i, Even (∑ j, L i j)) (hLcol : ∀ j, Even (∑ i, L i j))
    (ht : Even (Fintype.card τ)) (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hs : Fintype.card τ + Fintype.card ρ = s)
    (hcard : ((Fintype.card τ * Fintype.card G + Fintype.card ρ : ℕ) : ZMod 256) = (s : ZMod 256))
    (hseed : ∃ B C D, IsMH2 256 (fromBlocks A B C D : Matrix (τ ⊕ ρ) (τ ⊕ ρ) ℤ)) :
    MH2Exists 256 (Fintype.card τ * Fintype.card G + Fintype.card ρ) := by
  obtain ⟨B, C, D, hH⟩ := hseed
  have := mh2Exists_of_isMH2
    (cpatch_isMH2 A k s hk hloc hlocT L hL hLrow hLcol ht hp hs hcard B C D hH)
  simpa [Fintype.card_sum, Fintype.card_prod] using this

/-- The plain GS seed patch (`gs4_isMH`), two-sided. -/
theorem gs4_isMH2 (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1)
    (hcorr : ∀ u : G, u ≠ 0 → ((corrW w u : ℤ) : ZMod 256) = 0) : IsMH2 256 (patch4 w) :=
  patch4_isMH2 w hw hcorr

end Hadamard256
