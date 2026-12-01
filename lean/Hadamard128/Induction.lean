import Hadamard128.Tensor

/-!
# Lemma D: residue induction, and the conditional universal theorem

`compose_from_inputs` packages Lemma B with normalization.  A `ResidueRule M a` records the
ledger row `(b, d, T, h)` for residue `a` together with a coupling.  Given the finite base
orders `a + M j` (`j < h`) the induction yields `MH_M(a + M k)` for every `k`.
-/

open Matrix

namespace Hadamard128

/-- Lemma B with normalized inputs: inputs `MH_M(n_i)` with `n_i ≥ d`, `n_i ≡ N := Σ (n_i - d)`,
and `n_i ≢ 0` when `d = 2`, give an `MH_M(N)`. -/
theorem compose_from_inputs {M b d : ℕ} (hd : d = 1 ∨ d = 2)
    (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (hP : IsCoupling b d P)
    (n : Fin b → ℕ) (hn : ∀ i, d ≤ n i) (hin : ∀ i, MHExists M (n i))
    (hcong : ∀ i, (n i : ZMod M) = ((∑ i, (n i - d) : ℕ) : ZMod M))
    (hnz : d = 2 → ∀ i, (n i : ZMod M) ≠ 0) :
    MHExists M (∑ i, (n i - d)) := by
  have hdq : ∀ i, d + (n i - d) = n i := fun i => by have := hn i; omega
  refine compose_exists (q := fun i => n i - d) P hP (fun i => coreData_of_MH hd ?_ ?_) ?_
  · rw [hdq]; exact hin i
  · rw [hdq]; exact fun h2 => hnz h2 i
  · intro i; rw [hdq]; exact hcong i

/-- One ledger row: residue `a`, `b` inputs, `d ∈ {1,2}`, threshold `T = b(a-d) = a + M h`,
`1 ≤ h ≤ b`, `a ≢ 0 (mod M)`, and a coupling for `(b, d)`. -/
structure ResidueRule (M a : ℕ) where
  b : ℕ
  d : ℕ
  h : ℕ
  hd : d = 1 ∨ d = 2
  hda : d ≤ a
  hT : b * (a - d) = a + M * h
  h_pos : 1 ≤ h
  h_le : h ≤ b
  a_nz : (a : ZMod M) ≠ 0
  P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ
  hP : IsCoupling b d P

lemma sum_indicator (b j : ℕ) : ∑ i ∈ Finset.range b, (if i < j then 1 else 0) = min b j := by
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

/-- Core step: `b - j` inputs of order `a` and `j` inputs of order `a + K` (`K ≡ 0`). -/
lemma compose_step {M a : ℕ} (r : ResidueRule M a) (K j : ℕ) (hj : j ≤ r.b) (hK : (K : ZMod M) = 0)
    (ha : MHExists M a) (haK : 0 < j → MHExists M (a + K)) :
    MHExists M (r.b * (a - r.d) + K * j) := by
  let n : Fin r.b → ℕ := fun i => a + if (i : ℕ) < j then K else 0
  have hsum : ∑ i, (n i - r.d) = r.b * (a - r.d) + K * j := by
    have e : ∀ i : Fin r.b, n i - r.d = (a - r.d) + K * (if (i : ℕ) < j then 1 else 0) := by
      intro i; have := r.hda; simp only [n]; split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => if i < j then 1 else 0), sum_indicator,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, min_eq_right hj]
  have hna : ∀ i, (n i : ZMod M) = a := by
    intro i; simp only [n]; split_ifs <;> simp [hK]
  have hT : ((r.b * (a - r.d) : ℕ) : ZMod M) = a := by
    rw [r.hT]; push_cast; simp
  rw [← hsum]
  refine compose_from_inputs r.hd r.P r.hP n (fun i => by have := r.hda; simp only [n]; omega)
    (fun i => ?_) (fun i => ?_) (fun _ i => by rw [hna]; exact r.a_nz)
  · simp only [n]; split_ifs with h
    · exact haK (by omega)
    · simpa using ha
  · rw [hna, hsum]; push_cast; rw [← Nat.cast_mul, hT, hK]; simp

/-- **Lemma D** (residue induction): base orders `a + M j` for `j < h` give every `a + M k`. -/
theorem residue_induction {M a : ℕ} (r : ResidueRule M a)
    (hF : ∀ j < r.h, MHExists M (a + M * j)) : ∀ k, MHExists M (a + M * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have h0 : MHExists M a := by simpa using hF 0 r.h_pos
  by_cases hk : k < r.h
  · exact hF k hk
  push_neg at hk
  by_cases hj : k - r.h < r.h
  · -- T ≤ N < T + M h : `b - j` inputs of order `a`, `j` of order `a + M`
    have := compose_step r M (k - r.h) (by have := r.h_le; omega) (by simp) h0
      (fun hpos => by simpa using ih 1 (by omega))
    rw [r.hT] at this
    convert this using 1
    rw [mul_comm M (k - r.h)]; zify [hk]; ring
  · -- N ≥ T + M h : predecessor `N' = N - M h` and `b - 1` inputs of order `a`
    have := compose_step r (M * (k - r.h)) 1 (by have := r.h_le; have := r.h_pos; omega)
      (by simp) h0 (fun _ => ih (k - r.h) (by have := r.h_pos; omega))
    rw [r.hT] at this
    convert this using 1
    zify [hk]; ring

/-- **Conditional universal theorem** for modulus `M = 128`: given a ledger row for every
residue `a ≡ 4 (mod 8)` and the finite base orders, `MH_128(4L)` exists for all `L ≥ 1`. -/
theorem universal_of_rules (rule : ∀ a, a < 128 → a % 8 = 4 → ResidueRule 128 a)
    (hF : ∀ a (ha : a < 128) (h8 : a % 8 = 4), ∀ j < (rule a ha h8).h, MHExists 128 (a + 128 * j)) :
    ∀ L, 0 < L → MHExists 128 (4 * L) := by
  intro L hL
  obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := L) (by omega)
  have ha : 4 * u % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have h8 : 4 * u % 128 % 8 = 4 := by obtain ⟨t, rfl⟩ := hu; omega
  have hbase := residue_induction (rule _ ha h8) (hF _ ha h8) (4 * u / 128)
  rw [Nat.mod_add_div] at hbase
  have := mhExists_pow_two_mul hbase s
  convert this using 1; ring

end Hadamard128
