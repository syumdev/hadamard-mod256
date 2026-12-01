import Hadamard256Infl.Circ
import Hadamard256Infl.GSGen
import Hadamard256Infl.Inflation
import Hadamard256Infl.Corner

/-!
# Rank-2/4 inflation (Round 6, 32 orders; also the GS steps of the iterated chains)

Patch `K` = Goethals–Seidel array of four group-developed `±1` words over a finite abelian group
`G` (`|G| = p`), seed corner `cornerA4` (the GS array of ones), `t = 4`.  With `λ = s`:

* `K Kᵀ` is block diagonal with blocks `S(x,y) = corr(x - y)` (`gs_gram_gen`), so condition 1 of
  Lemma 4 is exactly `corr 0 ≡ 4`, `corr u ≡ 4 - s (u ≠ 0)` (mod 256);
* row sums of the blocks are `±` word sums, so `K R = R cornerA4` mod 256 when every word sum is `≡ 1`;
* `(p - 1) C Cᵀ ≡ 0` because `t = 4` is even and `256 ∣ 2 (p - 1)`.

`rank4_step` turns a seed with corner `cornerA4` into `MH_256(s + 4 (p - 1))`; `rank4_of_hadamard`
takes the seed from any exact Hadamard matrix of order `s ≥ 4` (`exact_corner4`).
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- GS array of four group-developed words. -/
def patch4 (w : Fin 4 → G → ℤ) : Matrix (Fin 4 × G) (Fin 4 × G) ℤ :=
  gsArray (circulant (w 0)) (circulant (w 1)) (circulant (w 2)) (circulant (w 3)) (rev ℤ G)

/-- Combined periodic autocorrelation. -/
def corrW (w : Fin 4 → G → ℤ) (u : G) : ℤ := ∑ k, xcorr (w k) (w k) u

/-- Which word sits in block `(p, q)` of the GS array. -/
def widx : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

lemma pm_neg {v : ℤ} (h : v = 1 ∨ v = -1) : -v = 1 ∨ -v = -1 := by
  rcases h with h | h <;> simp [h]

lemma pmC (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (k : Fin 4) :
    IsPM (circulant (w k)) := fun x y => by rw [circulant_apply]; exact hw _ _

lemma pmCR (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (k : Fin 4) :
    IsPM (circulant (w k) * rev ℤ G) := fun x y => by
  rw [mul_rev_apply, circulant_apply]; exact hw _ _

lemma pmCTR (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (k : Fin 4) :
    IsPM ((circulant (w k))ᵀ * rev ℤ G) := fun x y => by
  rw [mul_rev_apply, transpose_apply, circulant_apply]; exact hw _ _

lemma patch4_pm (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) : IsPM (patch4 w) := by
  rintro ⟨p, x⟩ ⟨q, y⟩
  fin_cases p <;> fin_cases q <;>
    simp only [patch4, gsArray, gsBlocks, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, neg_apply] <;>
    first
    | exact pmC w hw _ x y
    | exact pmCR w hw _ x y
    | exact pmCTR w hw _ x y
    | exact pm_neg (pmCR w hw _ x y)
    | exact pm_neg (pmCTR w hw _ x y)

lemma mul_rep_apply {α τ P : Type*} [CommRing α] [Fintype τ] [Fintype P] [DecidableEq τ]
    [DecidableEq P] {κ : Type*} (M : Matrix κ (τ × P) α) (i : κ) (q : τ) :
    (M * rep α τ P) i q = ∑ y, M i (q, y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
  · simp [rep]
  · intro b _ hb; simp [rep, hb]
  · simp

/-- Row sum of a matrix. -/
def rowsumM (M : Matrix G G ℤ) (x : G) : ℤ := ∑ y, M x y

lemma rowsumM_neg (M : Matrix G G ℤ) (x : G) : rowsumM (-M) x = -rowsumM M x := by
  simp [rowsumM, Finset.sum_neg_distrib]

lemma rowsumM_rev (M : Matrix G G ℤ) (x : G) : rowsumM (M * rev ℤ G) x = rowsumM M x :=
  rowsum_mul_rev M x

lemma rowsumM_circ (v : G → ℤ) (x : G) : rowsumM (circulant v) x = ∑ z, v z := rowsum_circ v x

lemma rowsumM_circT (v : G → ℤ) (x : G) : rowsumM (circulant v)ᵀ x = ∑ z, v z := rowsum_circT v x

lemma rowsum_patch4 (w : Fin 4 → G → ℤ) (p q : Fin 4) (x : G) :
    ∑ y, patch4 w (p, x) (q, y) = cornerA4 p q * ∑ z, w (widx p q) z := by
  have : ∑ y, patch4 w (p, x) (q, y) = rowsumM (gsBlocks (circulant (w 0)) (circulant (w 1))
      (circulant (w 2)) (circulant (w 3)) (rev ℤ G) p q) x := rfl
  rw [this]
  fin_cases p <;> fin_cases q <;>
    simp only [gsBlocks, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, rowsumM_neg, rowsumM_rev, rowsumM_circ, rowsumM_circT] <;>
    simp [cornerA4, widx]

lemma modM_patch4 (w : Fin 4 → G → ℤ) :
    modM 256 (patch4 w) = gsArray (circulant fun z => (w 0 z : ZMod 256))
      (circulant fun z => (w 1 z : ZMod 256)) (circulant fun z => (w 2 z : ZMod 256))
      (circulant fun z => (w 3 z : ZMod 256)) (rev (ZMod 256) G) := by
  ext ⟨p, x⟩ ⟨q, y⟩
  fin_cases p <;> fin_cases q <;>
    simp [patch4, gsArray, gsBlocks, mul_rev_apply, circulant_apply, modM]

lemma circ_set_comm (a b c d : G → ZMod 256) :
    ∀ X ∈ ({circulant a, circulant b, circulant c, circulant d, (circulant a)ᵀ, (circulant b)ᵀ,
        (circulant c)ᵀ, (circulant d)ᵀ} : Set (Matrix G G (ZMod 256))),
      ∀ Y ∈ ({circulant a, circulant b, circulant c, circulant d, (circulant a)ᵀ, (circulant b)ᵀ,
        (circulant c)ᵀ, (circulant d)ᵀ} : Set (Matrix G G (ZMod 256))), X * Y = Y * X := by
  have hc : ∀ X ∈ ({circulant a, circulant b, circulant c, circulant d, (circulant a)ᵀ,
      (circulant b)ᵀ, (circulant c)ᵀ, (circulant d)ᵀ} : Set (Matrix G G (ZMod 256))),
      ∃ v, X = circulant v := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, rfl⟩ | exact ⟨_, circ_transpose _⟩
  intro X hX Y hY
  obtain ⟨v, rfl⟩ := hc X hX
  obtain ⟨u, rfl⟩ := hc Y hY
  exact circ_comm v u

lemma rep_mid_apply {α τ P : Type*} [CommRing α] [Fintype τ] [Fintype P] [DecidableEq τ]
    [DecidableEq P] (M : Matrix τ τ α) (p q : τ) (x y : P) :
    (rep α τ P * M * (rep α τ P)ᵀ) (p, x) (q, y) = M p q := by
  rw [mul_repT_apply, rep_mul_apply]

theorem rank4_step (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corrW w u : ℤ) : ZMod 256) = if u = 0 then 4 else 4 - (s : ZMod 256))
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((4 * Fintype.card G + (s - 4) : ℕ) : ZMod 256) = ((4 + (s - 4) : ℕ) : ZMod 256))
    (hs : 4 ≤ s)
    (hseed : ∃ B C D, IsMH 256 (fromBlocks cornerA4 B C D : Matrix (Fin 4 ⊕ Fin (s - 4)) (Fin 4 ⊕ Fin (s - 4)) ℤ)) :
    MHExists 256 (4 * Fintype.card G + (s - 4)) := by
  obtain ⟨B, C, D, hH⟩ := hseed
  have hsN : ((Fintype.card (Fin 4) + Fintype.card (Fin (s - 4)) : ℕ) : ZMod 256) = (s : ZMod 256) := by
    simp only [Fintype.card_fin]; congr 1; omega
  have hmain : IsMH 256 (inflate (patch4 w) B C D) := by
    apply isMH_inflate cornerA4 B C D (patch4 w) hH (patch4_pm w hw)
    · -- condition 1
      rw [hsN, modM_patch4]
      refine Matrix.ext fun ⟨p, x⟩ ⟨q, y⟩ => ?_
      rw [gs_gram_gen (circulant fun z => (w 0 z : ZMod 256)) (circulant fun z => (w 1 z : ZMod 256))
        (circulant fun z => (w 2 z : ZMod 256)) (circulant fun z => (w 3 z : ZMod 256))
        (rev (ZMod 256) G) _ rev_mul_rev rev_transpose (circ_mul_rev _) (circ_mul_rev _)
        (circ_mul_rev _) (circ_mul_rev _) (circ_set_comm _ _ _ _) rfl]
      have hA : modM 256 cornerA4 * (modM 256 cornerA4)ᵀ = (4 : ZMod 256) • 1 := by
        rw [← modM_transpose, ← modM_mul]; decide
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
    · -- condition 2: K R = R cornerA4 mod 256
      have : modM 256 (patch4 w) * rep (ZMod 256) (Fin 4) G = rep (ZMod 256) (Fin 4) G * modM 256 cornerA4 := by
        refine Matrix.ext fun ⟨p, x⟩ q => ?_
        rw [mul_rep_apply, rep_mul_apply]
        simp only [modM, map_apply, Int.coe_castRingHom]
        rw [← Int.cast_sum, rowsum_patch4]
        have h1 := hsum (widx p q)
        push_cast at h1 ⊢
        rw [h1, mul_one]
      rw [this, sub_self, Matrix.zero_mul]
    · exact ccT_zero C (fun i j => hH.pm (Sum.inr i) (Sum.inl j)) (by decide) hp
    · simpa [Fintype.card_fin] using hcard
  have := mhExists_of_isMH hmain
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm] using this

/-- Rank-4 inflation from any exact Hadamard seed of order `s ≥ 4`. -/
theorem rank4_of_hadamard (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corrW w u : ℤ) : ZMod 256) = if u = 0 then 4 else 4 - (s : ZMod 256))
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((4 * Fintype.card G + (s - 4) : ℕ) : ZMod 256) = ((4 + (s - 4) : ℕ) : ZMod 256))
    (hs : 4 ≤ s) (H : Matrix (Fin s) (Fin s) ℤ) (hpm : IsPM H) (hex : H * Hᵀ = (s : ℤ) • 1) :
    MHExists 256 (4 * Fintype.card G + (s - 4)) :=
  rank4_step w hw s hcorr hsum hp hcard hs (exact_corner4 H hpm hex hs)

end Hadamard256
