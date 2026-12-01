import Hadamard256Infl.RankFour

/-!
# Rank-2 inflation (Round 6: 8380, 10172)

Patch `[[a, -bR], [bR, a]]` of two group-developed words; corner `A2 = [[1,-1],[1,1]]`, `t = 2`.
The Gram matrix is read off `gs_gram_gen` with `c = d = 0`: the two extra block columns of the
GS array vanish, so the rank-2 Gram is the restriction of the GS Gram to block indices `{0, 1}`.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {α : Type*} [CommRing α]

/-- `Fin 2 ↪ Fin 4`. -/
def emb2 (p : Fin 2) : Fin 4 := Fin.castLE (by norm_num) p

/-- The rank-2 array as the `{0,1}` block part of a GS array with `c = d = 0`. -/
def arr2 (a b : Matrix G G α) : Matrix (Fin 2 × G) (Fin 2 × G) α :=
  of fun x y => gsBlocks a b 0 0 (rev α G) (emb2 x.1) (emb2 y.1) x.2 y.2

lemma arr2_gram_apply (a b : Matrix G G α) (p q : Fin 2) (x y : G) :
    (arr2 a b * (arr2 a b)ᵀ) (p, x) (q, y) =
      (gsArray a b 0 0 (rev α G) * (gsArray a b 0 0 (rev α G))ᵀ) (emb2 p, x) (emb2 q, y) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, arr2, of_apply, gsArray,
    Fin.sum_univ_two, Fin.sum_univ_four]
  have e2 : (emb2 0 : Fin 4) = 0 := rfl
  have e3 : (emb2 1 : Fin 4) = 1 := rfl
  fin_cases p <;> fin_cases q <;>
    simp [e2, e3, gsBlocks, Matrix.zero_mul, Matrix.neg_apply, Matrix.zero_apply, transpose_zero]

def patch2 (w : Fin 2 → G → ℤ) : Matrix (Fin 2 × G) (Fin 2 × G) ℤ :=
  arr2 (circulant (w 0)) (circulant (w 1))

def corr2 (w : Fin 2 → G → ℤ) (u : G) : ℤ := ∑ k, xcorr (w k) (w k) u

lemma patch2_apply (w : Fin 2 → G → ℤ) (p q : Fin 2) (x y : G) :
    patch2 w (p, x) (q, y) =
      if p = 0 then (if q = 0 then w 0 (x - y) else -w 1 (x + y))
      else (if q = 0 then w 1 (x + y) else w 0 (x - y)) := by
  have e2 : (emb2 0 : Fin 4) = 0 := rfl
  have e3 : (emb2 1 : Fin 4) = 1 := rfl
  fin_cases p <;> fin_cases q <;>
    simp [patch2, arr2, e2, e3, gsBlocks, mul_rev_apply, circulant_apply, sub_neg_eq_add]

lemma patch2_pm (w : Fin 2 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) : IsPM (patch2 w) := by
  rintro ⟨p, x⟩ ⟨q, y⟩
  rw [patch2_apply]
  split_ifs
  · exact hw _ _
  · exact pm_neg (hw _ _)
  · exact hw _ _
  · exact hw _ _

lemma modM_patch2 (w : Fin 2 → G → ℤ) :
    modM 256 (patch2 w) = arr2 (circulant fun z => (w 0 z : ZMod 256))
      (circulant fun z => (w 1 z : ZMod 256)) := by
  have e2 : (emb2 0 : Fin 4) = 0 := rfl
  have e3 : (emb2 1 : Fin 4) = 1 := rfl
  ext ⟨p, x⟩ ⟨q, y⟩
  fin_cases p <;> fin_cases q <;>
    simp [patch2, arr2, e2, e3, gsBlocks, mul_rev_apply, circulant_apply, modM]

lemma rowsum_patch2 (w : Fin 2 → G → ℤ) (p q : Fin 2) (x : G) :
    ∑ y, patch2 w (p, x) (q, y) = A2 p q * ∑ z, w (if p = q then 0 else 1) z := by
  simp only [patch2_apply]
  fin_cases p <;> fin_cases q <;> simp [A2]
  · exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
  · exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  · exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  · exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)

theorem rank2_step (w : Fin 2 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1) (s : ℕ)
    (hcorr : ∀ u : G, ((corr2 w u : ℤ) : ZMod 256) = if u = 0 then 2 else 2 - (s : ZMod 256))
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = 1)
    (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hcard : ((2 * Fintype.card G + (s - 2) : ℕ) : ZMod 256) = ((2 + (s - 2) : ℕ) : ZMod 256))
    (hs : 2 ≤ s)
    (hseed : ∃ B C D, IsMH 256 (fromBlocks A2 B C D : Matrix (Fin 2 ⊕ Fin (s - 2)) (Fin 2 ⊕ Fin (s - 2)) ℤ)) :
    MHExists 256 (2 * Fintype.card G + (s - 2)) := by
  obtain ⟨B, C, D, hH⟩ := hseed
  have hsN : ((Fintype.card (Fin 2) + Fintype.card (Fin (s - 2)) : ℕ) : ZMod 256) = (s : ZMod 256) := by
    simp only [Fintype.card_fin]; congr 1; omega
  have hmain : IsMH 256 (inflate (patch2 w) B C D) := by
    apply isMH_inflate A2 B C D (patch2 w) hH (patch2_pm w hw)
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
      have hA : modM 256 A2 * (modM 256 A2)ᵀ = (2 : ZMod 256) • 1 := by
        rw [← modM_transpose, ← modM_mul]; decide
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
    · have : modM 256 (patch2 w) * rep (ZMod 256) (Fin 2) G = rep (ZMod 256) (Fin 2) G * modM 256 A2 := by
        refine Matrix.ext fun ⟨p, x⟩ q => ?_
        rw [mul_rep_apply, rep_mul_apply]
        simp only [modM, map_apply, Int.coe_castRingHom]
        rw [← Int.cast_sum, rowsum_patch2]
        have h1 := hsum (if p = q then 0 else 1)
        push_cast at h1 ⊢
        rw [h1, mul_one]
      rw [this, sub_self, Matrix.zero_mul]
    · exact ccT_zero C (fun i j => hH.pm (Sum.inr i) (Sum.inl j)) (by decide) hp
    · simpa [Fintype.card_fin] using hcard
  have := mhExists_of_isMH hmain
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm] using this

end Hadamard256
