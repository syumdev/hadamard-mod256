import Hadamard128.MultigroupGS
import GSCheck

/-!
# Soundness of the native GS-word checker

`checkGSN_sound`: if `GSCheck.checkGSN M n W = true` then `MHExists M n`.  The proof unfolds the
`Bool` checker into premises 1–3 of Lemma A (`Hadamard128.multigroup_exists`) for the cyclic
groups `ℤ/m_a`, `m_a = W[a][0].size`, with words `w a i x = W[a][i][x.val]`.
-/

open Finset

namespace Hadamard256

open GSCheck Hadamard128

lemma sumAux_eq (f : ℕ → ℤ) (n : ℕ) (acc : ℤ) : sumAux f n acc = acc + ∑ i ∈ range n, f i := by
  induction n generalizing acc with
  | zero => simp [sumAux]
  | succ n ih => rw [sumAux, ih, sum_range_succ]; ring

lemma sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  simp [sumTo, sumAux_eq]

lemma natSumAux_eq (f : ℕ → ℕ) (n acc : ℕ) : natSumAux f n acc = acc + ∑ i ∈ range n, f i := by
  induction n generalizing acc with
  | zero => simp [natSumAux]
  | succ n ih => rw [natSumAux, ih, sum_range_succ]; ring

lemma natSumTo_eq (f : ℕ → ℕ) (n : ℕ) : natSumTo f n = ∑ i ∈ range n, f i := by
  simp [natSumTo, natSumAux_eq]

lemma allTo_iff (p : ℕ → Bool) (n : ℕ) : allTo p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih =>
    rw [allTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · subst h; exact h1
    · intro h; exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

lemma sum_zmod_val {n : ℕ} [NeZero n] (H : ℕ → ℤ) : ∑ x : ZMod n, H x.val = ∑ i ∈ range n, H i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact Fin.sum_univ_eq_sum_range H (k + 1)

lemma emod_cast {M : ℕ} {z : ℤ} (h : z % (M : ℤ) = 0) : ((z : ℤ) : ZMod M) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd z M).mpr (Int.dvd_of_emod_eq_zero h)

/-- **Soundness of the GS-word checker.** -/
theorem checkGSN_sound (M n : ℕ) (W : Groups) (h : checkGSN M n W = true) : MHExists M n := by
  simp only [checkGSN, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hS, h1⟩, h2⟩, h3⟩, hn⟩ := h
  rw [okShape, allTo_iff] at hS
  rw [okP1, allTo_iff] at h1
  rw [okP2, allTo_iff] at h2
  rw [okP3, allTo_iff] at h3
  set g := W.size
  let m : Fin g → ℕ := fun a => gsz W a.val
  have : ∀ a, NeZero (m a) := fun a => by
    have := hS a.val a.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨Nat.pos_iff_ne_zero.mp this.1⟩
  let w : ∀ a, Fin 4 → ZMod (m a) → ℤ := fun a i x => wd W a.val i.val x.val
  have hL : (∑ c, m c : ℕ) = total W := by
    rw [total, natSumTo_eq]; exact Fin.sum_univ_eq_sum_range (fun c => gsz W c) g
  have hrs : ∀ a i, (∑ t, w a i t) = rsum W a.val i.val := by
    intro a i; rw [rsum, sumTo_eq]; exact sum_zmod_val (fun x => wd W a.val i.val x)
  have hsum4 : ∀ F : ℕ → ℤ, (∑ i : Fin 4, F i.val) = ∑ i ∈ range 4, F i :=
    fun F => Fin.sum_univ_eq_sum_range F 4
  have key := multigroup_exists M w ?_ ?_ ?_ ?_
  · rwa [hL, hn] at key
  · -- entries are signs
    intro a i t
    have := hS a.val a.isLt
    simp only [Bool.and_eq_true, allTo_iff] at this
    have hx := this.2 i.val i.isLt t.val (ZMod.val_lt t)
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    exact hx
  · -- premise 1
    intro a t ht
    have hv : t.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have := (allTo_iff _ _).mp (h1 a.val a.isLt) t.val (ZMod.val_lt t)
    simp only [Bool.or_eq_true, beq_iff_eq, hv, false_or] at this
    have hc := emod_cast (M := M) this
    have hac : (∑ i, ∑ x, w a i x * w a i (x + t) : ℤ) = autoc W a.val t.val := by
      rw [autoc, sumTo_eq, ← hsum4]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sumTo_eq, ← sum_zmod_val]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [w, ZMod.val_add]; rfl
    rw [hac, hL]
    push_cast at hc ⊢
    rw [sub_eq_zero] at hc
    rw [hc]
  · -- premise 2
    intro a b hab i j
    have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
    have := (allTo_iff _ _).mp (h2 a.val a.isLt) b.val b.isLt
    simp only [Bool.or_eq_true, beq_iff_eq, hab', false_or, allTo_iff] at this
    have hc := emod_cast (M := M) (by simpa using this i.val i.isLt j.val j.isLt)
    rw [hrs, hrs, hrs, hrs]
    push_cast at hc ⊢
    rw [sub_eq_zero] at hc
    exact hc
  · -- premise 3
    intro a b hab
    have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
    have := (allTo_iff _ _).mp (h3 a.val a.isLt) b.val b.isLt
    simp only [Bool.or_eq_true, beq_iff_eq, hab', false_or] at this
    have hc := emod_cast (M := M) (by simpa using this)
    have hs : (∑ i : Fin 4, ((∑ t, w a i t) + ∑ t, w b i t) : ℤ)
        = sumTo (fun i => rsum W a.val i + rsum W b.val i) 4 := by
      rw [sumTo_eq, ← hsum4]
      exact Finset.sum_congr rfl (fun i _ => by rw [hrs, hrs])
    rw [hs, hL]
    push_cast at hc ⊢
    linear_combination hc

end Hadamard256
