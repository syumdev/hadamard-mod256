import Two.Patch
import L4.All

/-!
# Track L4 certificates, two-sided

`checkAbel_sound2` / `checkBord_sound2`: same proofs as `L4.checkAbel_sound` / `checkBord_sound`,
ending in the two-sided `patch4_isMH2` / `bordered_isMH2`.  The 14 instances reuse the existing
native certificates `L4.check<n>`.
-/

open Matrix Finset

namespace Hadamard256.L4

open Hadamard128 Hadamard256 L4Check GSCheck

theorem checkAbel_sound2 (n t s : ℕ) (W : Words) (h : checkAbel n t s W = true) : MH2Exists 256 n := by
  simp only [checkAbel, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hW, hn⟩, hc⟩ := h
  obtain ⟨ht, hs⟩ := okWords_pos W t s hW
  have : NeZero t := ⟨by omega⟩
  have : NeZero s := ⟨by omega⟩
  have key := patch4_isMH2 (wfun W t s) (okWords_pm W t s hW)
    (fun u hu => by simpa using okCorr_apply W t s 0 hc u hu)
  have := mh2Exists_of_isMH2 key
  rwa [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card, hn] at this

theorem checkBord_sound2 (n t s : ℕ) (W : Words) (h : checkBord n t s W = true) : MH2Exists 256 n := by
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
  have key := bordered_isMH2 (wfun W t s) (okWords_pm W t s hW)
    (fun u hu => okCorr_apply W t s (-4) hc u hu) hsum'
  have := mh2Exists_of_isMH2 key
  rwa [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card,
    hn] at this

theorem mh2_116 : MH2Exists 256 116 := checkAbel_sound2 116 1 29 _ check116
theorem mh2_14812 : MH2Exists 256 14812 := checkAbel_sound2 14812 23 161 _ check14812
theorem mh2_156 : MH2Exists 256 156 := checkAbel_sound2 156 1 39 _ check156
theorem mh2_16308 : MH2Exists 256 16308 := checkAbel_sound2 16308 9 453 _ check16308
theorem mh2_1676 : MH2Exists 256 1676 := checkBord_sound2 1676 1 418 _ check1676
theorem mh2_172 : MH2Exists 256 172 := checkAbel_sound2 172 1 43 _ check172
theorem mh2_1772 : MH2Exists 256 1772 := checkBord_sound2 1772 1 442 _ check1772
theorem mh2_2092 : MH2Exists 256 2092 := checkBord_sound2 2092 1 522 _ check2092
theorem mh2_2292 : MH2Exists 256 2292 := checkBord_sound2 2292 1 572 _ check2292
theorem mh2_26604 : MH2Exists 256 26604 := checkAbel_sound2 26604 3 2217 _ check26604
theorem mh2_45036 : MH2Exists 256 45036 := checkAbel_sound2 45036 9 1251 _ check45036
theorem mh2_668 : MH2Exists 256 668 := checkBord_sound2 668 1 166 _ check668
theorem mh2_716 : MH2Exists 256 716 := checkBord_sound2 716 1 178 _ check716
theorem mh2_92 : MH2Exists 256 92 := checkAbel_sound2 92 1 23 _ check92

theorem l4_orders2 : ∀ n ∈ l4Orders, MH2Exists 256 n := by
  intro n hn
  simp only [l4Orders, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mh2_92
  · exact mh2_116
  · exact mh2_156
  · exact mh2_172
  · exact mh2_668
  · exact mh2_716
  · exact mh2_1676
  · exact mh2_1772
  · exact mh2_2092
  · exact mh2_2292
  · exact mh2_14812
  · exact mh2_16308
  · exact mh2_26604
  · exact mh2_45036

end Hadamard256.L4
