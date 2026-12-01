import Hadamard256Infl.Bordered
import Hadamard256.GSCheckSound
import L4Check

/-!
# Soundness of the Track L4 checkers

* `patch4_isMH`: the GS array of four group-developed `±1` words over any finite abelian group `G`
  whose combined periodic autocorrelation vanishes mod 256 at every nonzero shift is `MH_256(4|G|)`.
* `checkAbel_sound` / `checkBord_sound`: the core-only `Bool` checkers on `ZMod t × ZMod s` data
  imply `MHExists 256 n` (plain GS via `patch4_isMH`; four-row border via `bordered_isMH`).
-/

open Matrix Finset

namespace Hadamard256.L4

open Hadamard128 Hadamard256 L4Check GSCheck

set_option linter.unusedSectionVars false

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- GS array of group-developed words with vanishing combined autocorrelation (mod 256). -/
theorem patch4_isMH (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1)
    (hcorr : ∀ u : G, u ≠ 0 → ((corrW w u : ℤ) : ZMod 256) = 0) : IsMH 256 (patch4 w) := by
  have hcorr0 : (corrW w 0 : ℤ) = 4 * Fintype.card G := by
    simp only [corrW, xcorr, zero_add]
    have : ∀ k z, w k z * w k z = 1 := by
      intro k z; rcases hw k z with h | h <;> simp [h]
    simp [this]
  refine ⟨patch4_pm w hw, ?_⟩
  have card : (Fintype.card (Fin 4 × G) : ZMod 256) = 4 * Fintype.card G := by
    simp [Fintype.card_prod]
  rw [card]
  refine Matrix.ext fun ⟨p, x⟩ ⟨q, y⟩ => ?_
  rw [modM_patch4, gs_gram_gen (circulant fun z => (w 0 z : ZMod 256)) (circulant fun z => (w 1 z : ZMod 256))
    (circulant fun z => (w 2 z : ZMod 256)) (circulant fun z => (w 3 z : ZMod 256))
    (rev (ZMod 256) G) _ rev_mul_rev rev_transpose (circ_mul_rev _) (circ_mul_rev _)
    (circ_mul_rev _) (circ_mul_rev _) (circ_set_comm _ _ _ _) rfl]
  simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.add_apply, circ_mul_circT_apply, if_true, true_and, mul_one]
      have := congrArg (fun z : ℤ => (z : ZMod 256)) hcorr0
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      push_cast at this
      simp only [xcorr, sub_self]; rw [this]
    · simp only [Matrix.add_apply, circ_mul_circT_apply, if_true, true_and, hxy, if_false, mul_zero]
      have := hcorr (x - y) (sub_ne_zero.mpr hxy)
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      push_cast at this
      simp only [xcorr]; rw [this]
  · simp [hpq]

end

/-! ### From flat data on `ZMod t × ZMod s` -/

section data
variable (W : Words) (t s : ℕ)

/-- The word `i` as a function on `ZMod t × ZMod s`. -/
def wfun (i : Fin 4) (x : ZMod t × ZMod s) : ℤ := L4Check.wd W i.val (x.1.val * s + x.2.val)

lemma idx_lt [NeZero t] [NeZero s] (x : ZMod t × ZMod s) : x.1.val * s + x.2.val < t * s := by
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt x.2
  calc x.1.val * s + x.2.val < x.1.val * s + s := by omega
    _ = (x.1.val + 1) * s := by ring
    _ ≤ t * s := Nat.mul_le_mul_right _ h1

lemma sum_prod_zmod [NeZero t] [NeZero s] (H : ℕ → ℕ → ℤ) :
    ∑ x : ZMod t × ZMod s, H x.1.val x.2.val = ∑ a ∈ range t, ∑ b ∈ range s, H a b := by
  rw [Fintype.sum_prod_type]
  rw [sum_zmod_val (fun a => ∑ y : ZMod s, H a y.val)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact sum_zmod_val (fun b => H a b)

lemma corrW_eq [NeZero t] [NeZero s] (u : ZMod t × ZMod s) :
    corrW (wfun W t s) u = corrAt W t s u.1.val u.2.val := by
  rw [corrW, corrAt, sumTo_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [xcorr, sumTo_eq]
  simp only [sumTo_eq]
  rw [← sum_prod_zmod t s (fun a b => wd W i.val (a * s + b) *
    wd W i.val (((u.1.val + a) % t) * s + (u.2.val + b) % s))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [wfun, Prod.fst_add, Prod.snd_add, ZMod.val_add]
  ring

lemma rsum_eq [NeZero t] [NeZero s] (i : Fin 4) :
    ∑ z, wfun W t s i z = L4Check.rsum W t s i.val := by
  rw [L4Check.rsum, sumTo_eq]
  simp only [sumTo_eq]
  exact sum_prod_zmod t s (fun a b => wd W i.val (a * s + b))

lemma okWords_pm (h : okWords W t s = true) [NeZero t] [NeZero s] :
    ∀ k z, wfun W t s k z = 1 ∨ wfun W t s k z = -1 := by
  intro k z
  simp only [okWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, allTo_iff] at h
  have := (h.2 k.val k.isLt).2 _ (idx_lt t s z)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  exact this

lemma okWords_pos (h : okWords W t s = true) : 0 < t ∧ 0 < s := by
  simp only [okWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

lemma okCorr_apply [NeZero t] [NeZero s] (c : ℤ) (h : okCorr W t s c = true)
    (u : ZMod t × ZMod s) (hu : u ≠ 0) : ((corrW (wfun W t s) u : ℤ) : ZMod 256) = c := by
  rw [okCorr, allTo_iff] at h
  have h1 := (allTo_iff _ _).mp (h u.1.val (ZMod.val_lt u.1)) u.2.val (ZMod.val_lt u.2)
  have hnz : ¬ (u.1.val = 0 ∧ u.2.val = 0) := by
    rintro ⟨h1, h2⟩
    apply hu
    exact Prod.ext ((ZMod.val_eq_zero _).mp h1) ((ZMod.val_eq_zero _).mp h2)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  have h2 : (corrAt W t s u.1.val u.2.val - c) % 256 = 0 := by
    rcases h1 with h1 | h1
    · exact absurd h1 hnz
    · simpa using h1
  have h3 := emod_cast (M := 256) h2
  push_cast at h3
  rw [corrW_eq, ← sub_eq_zero]
  exact_mod_cast h3

end data

/-- **Soundness of `checkAbel`.** -/
theorem checkAbel_sound (n t s : ℕ) (W : Words) (h : checkAbel n t s W = true) : MHExists 256 n := by
  simp only [checkAbel, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hW, hn⟩, hc⟩ := h
  obtain ⟨ht, hs⟩ := okWords_pos W t s hW
  have : NeZero t := ⟨by omega⟩
  have : NeZero s := ⟨by omega⟩
  have key := patch4_isMH (wfun W t s) (okWords_pm W t s hW)
    (fun u hu => by simpa using okCorr_apply W t s 0 hc u hu)
  have := mhExists_of_isMH key
  rwa [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card, hn] at this

/-- **Soundness of `checkBord`.** -/
theorem checkBord_sound (n t s : ℕ) (W : Words) (h : checkBord n t s W = true) : MHExists 256 n := by
  simp only [checkBord, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hW, hn⟩, hc⟩, hsum⟩ := h
  obtain ⟨ht, hs⟩ := okWords_pos W t s hW
  have : NeZero t := ⟨by omega⟩
  have : NeZero s := ⟨by omega⟩
  have hsum' : ∀ k : Fin 4, ((∑ z, wfun W t s k z : ℤ) : ZMod 256) = if k = 0 then 2 else 0 := by
    intro k
    rw [rsum_eq]
    have := (allTo_iff _ _).mp hsum k.val k.isLt
    simp only [beq_iff_eq] at this
    have h3 := emod_cast (M := 256) (by simpa using this)
    push_cast at h3
    rw [← sub_eq_zero]
    fin_cases k <;> simpa using h3
  have key := bordered_isMH (wfun W t s) (okWords_pm W t s hW)
    (fun u hu => okCorr_apply W t s (-4) hc u hu) hsum'
  have := mhExists_of_isMH key
  rwa [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card,
    hn] at this

end Hadamard256.L4
