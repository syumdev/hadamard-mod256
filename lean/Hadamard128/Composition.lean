import Hadamard128.CompositionCore

/-!
# Lemma B: core composition

Inputs are given in decomposed ("core") form `CoreData M d q`, which is what the normalization
step (`Normalize.lean`) extracts from an `MH_M(d+q)`.  The composed matrix is
`blockDiagonal' D + blockDiagonal' E * P * blockDiagonal' B`, whose `(i,j)` block is `D_i`
when `i = j` (the diagonal blocks of `P` vanish) and `E_i P_ij B_j` otherwise.
-/

open Matrix

namespace Hadamard128

/-- A signed unit row vector: exactly one nonzero entry, equal to `±1`. -/
def SignedUnit {k : Type*} [DecidableEq k] (v : k → ℤ) : Prop :=
  ∃ c s, (s = (1 : ℤ) ∨ s = -1) ∧ ∀ c', v c' = if c' = c then s else 0

/-- Coupling matrix of Lemma B: `bd × bd`, skew, `P Pᵀ = (b-1) I`, zero diagonal `d × d` blocks,
and every row of an off-diagonal block is a signed unit vector (true of signed permutations). -/
structure IsCoupling (b d : ℕ) (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) : Prop where
  skew : Pᵀ = -P
  orth : P * Pᵀ = ((b : ℤ) - 1) • (1 : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ)
  diag_zero : ∀ i c c', P ⟨i, c⟩ ⟨i, c'⟩ = 0
  off_row : ∀ i j, i ≠ j → ∀ c, SignedUnit (fun c' => P ⟨i, c⟩ ⟨j, c'⟩)

/-- Decomposed form of a normalized `MH_M(d+q)` `[[H_d, B], [E H_d, D]]`. -/
structure CoreData (M d q : ℕ) where
  B : Matrix (Fin d) (Fin q) ℤ
  D : Matrix (Fin q) (Fin q) ℤ
  E : Matrix (Fin q) (Fin d) ℤ
  B_pm : IsPM B
  D_pm : IsPM D
  E_row : ∀ x, SignedUnit (E x)
  hBB : modM M B * (modM M B)ᵀ = (q : ZMod M) • (1 : Matrix (Fin d) (Fin d) (ZMod M))
  hDB : modM M D * (modM M B)ᵀ = -((d : ZMod M) • modM M E)
  hDD : modM M D * (modM M D)ᵀ
      = ((d + q : ℕ) : ZMod M) • (1 : Matrix (Fin q) (Fin q) (ZMod M))
        - (d : ZMod M) • (modM M E * (modM M E)ᵀ)

section
variable {M b d : ℕ} {q : Fin b → ℕ}

/-- The composed matrix. -/
def composed (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (C : ∀ i, CoreData M d (q i)) :
    Matrix (Σ i, Fin (q i)) (Σ i, Fin (q i)) ℤ :=
  blockDiagonal' (fun i => (C i).D) + blockDiagonal' (fun i => (C i).E) * P * blockDiagonal' (fun i => (C i).B)

lemma bd_mul_apply {m' : Fin b → Type*} [∀ i, Fintype (m' i)] {κ : Type*}
    (E : ∀ i, Matrix (m' i) (Fin d) ℤ) (Y : Matrix (Σ _ : Fin b, Fin d) κ ℤ) (i : Fin b) (x : m' i) (z : κ) :
    (blockDiagonal' E * Y) ⟨i, x⟩ z = ∑ c, E i x c * Y ⟨i, c⟩ z := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    exact Finset.sum_eq_zero fun c _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk), zero_mul]
  · simp

lemma mul_bd_apply {n' : Fin b → Type*} {ρ : Type*}
    (Y : Matrix ρ (Σ _ : Fin b, Fin d) ℤ) (B : ∀ i, Matrix (Fin d) (n' i) ℤ) (r : ρ) (j : Fin b) (y : n' j) :
    (Y * blockDiagonal' B) r ⟨j, y⟩ = ∑ c, Y r ⟨j, c⟩ * B j c y := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    exact Finset.sum_eq_zero fun c _ => by rw [blockDiagonal'_apply_ne _ _ _ hk, mul_zero]
  · simp

lemma signedUnit_sum {k : Type*} [Fintype k] [DecidableEq k] {v : k → ℤ} (hv : SignedUnit v)
    (w : k → ℤ) : ∃ c s, (s = (1 : ℤ) ∨ s = -1) ∧ ∑ c', v c' * w c' = s * w c := by
  obtain ⟨c, s, hs, hv⟩ := hv
  refine ⟨c, s, hs, ?_⟩
  simp only [hv, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem composed_pm (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (hP : IsCoupling b d P)
    (C : ∀ i, CoreData M d (q i)) : IsPM (composed P C) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  have hX : (blockDiagonal' (fun i => (C i).E) * P * blockDiagonal' (fun i => (C i).B)) ⟨i, x⟩ ⟨j, y⟩
      = ∑ c, (∑ c', (C i).E x c' * P ⟨i, c'⟩ ⟨j, c⟩) * (C j).B c y := by
    rw [mul_bd_apply]; simp only [bd_mul_apply]
  obtain ⟨c0, s, hs, hE⟩ := (C i).E_row x
  have hrow : ∀ c, (∑ c', (C i).E x c' * P ⟨i, c'⟩ ⟨j, c⟩) = s * P ⟨i, c0⟩ ⟨j, c⟩ := by
    intro c
    simp only [hE, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [composed, Matrix.add_apply, hX, hrow]
  by_cases hij : i = j
  · subst hij
    simp only [blockDiagonal'_apply_eq, hP.diag_zero, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
    exact (C i).D_pm x y
  · rw [blockDiagonal'_apply_ne _ _ _ hij, zero_add]
    obtain ⟨c1, s', hs', hrowP⟩ := hP.off_row i j hij c0
    simp only [hrowP, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases (C j).B_pm c1 y with h | h <;>
      simp [h]

theorem composed_gram (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (hP : IsCoupling b d P)
    (C : ∀ i, CoreData M d (q i))
    (hcong : ∀ i, ((d + q i : ℕ) : ZMod M) = ((∑ i, q i : ℕ) : ZMod M)) :
    modM M (composed P C) * (modM M (composed P C))ᵀ
      = ((∑ i, q i : ℕ) : ZMod M) • (1 : Matrix (Σ i, Fin (q i)) (Σ i, Fin (q i)) (ZMod M)) := by
  set N : ZMod M := ((∑ i, q i : ℕ) : ZMod M)
  have hq : ∀ i, (q i : ZMod M) = N - d := by
    intro i; rw [← hcong i]; push_cast; ring
  have e1 : modM M (composed P C) = blockDiagonal' (fun i => modM M (C i).D)
      + blockDiagonal' (fun i => modM M (C i).E) * modM M P * blockDiagonal' (fun i => modM M (C i).B) := by
    unfold composed modM
    rw [Matrix.map_add, Matrix.map_mul, Matrix.map_mul, blockDiagonal'_map _ _ (map_zero _),
      blockDiagonal'_map _ _ (map_zero _), blockDiagonal'_map _ _ (map_zero _)]
    exact fun a b => map_add _ a b
  have hc : ((b : ZMod M) - 1) * (N - d) = d := by
    have hN : N = ∑ i : Fin b, (q i : ZMod M) := by simp [N]
    have h2 : (∑ i : Fin b, (q i : ZMod M)) = ∑ _i : Fin b, (N - d) :=
      Finset.sum_congr rfl (fun i _ => hq i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have e : N = (b : ZMod M) * (N - d) := hN.trans h2
    linear_combination (-1 : ZMod M) * e
  have hPP : modM M P * (modM M P)ᵀ = ((b : ZMod M) - 1) • 1 := by
    rw [← modM_transpose, ← modM_mul, hP.orth, modM_smul_one]
    push_cast; rfl
  have hskew : (modM M P)ᵀ = -modM M P := by
    rw [← modM_transpose, hP.skew]; ext; simp
  have h := compose_gram (blockDiagonal' fun i => modM M (C i).D)
    (blockDiagonal' fun i => modM M (C i).E) (blockDiagonal' fun i => modM M (C i).B) (modM M P)
    N (d : ZMod M) ((b : ZMod M) - 1) ?_ ?_ ?_ hskew hPP hc
  · rw [e1]
    exact h
  · rw [blockDiagonal'_transpose, ← blockDiagonal'_mul]
    simp_rw [(C _).hBB, hq]
    rw [show (fun i : Fin b => (N - (d : ZMod M)) • (1 : Matrix (Fin d) (Fin d) (ZMod M)))
        = (N - (d : ZMod M)) • (1 : ∀ _ : Fin b, Matrix (Fin d) (Fin d) (ZMod M)) from rfl,
      blockDiagonal'_smul, blockDiagonal'_one]
  · rw [blockDiagonal'_transpose, ← blockDiagonal'_mul]
    simp_rw [(C _).hDB]
    rw [show (fun i : Fin b => -((d : ZMod M) • modM M (C i).E))
        = -((d : ZMod M) • fun i => modM M (C i).E) from rfl, blockDiagonal'_neg, blockDiagonal'_smul]
  · rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, blockDiagonal'_transpose,
      ← blockDiagonal'_mul]
    simp_rw [(C _).hDD, hcong]
    rw [show (fun i : Fin b => N • (1 : Matrix (Fin (q i)) (Fin (q i)) (ZMod M))
          - (d : ZMod M) • (modM M (C i).E * (modM M (C i).E)ᵀ))
        = N • (1 : ∀ i : Fin b, Matrix (Fin (q i)) (Fin (q i)) (ZMod M))
          - (d : ZMod M) • (fun i => modM M (C i).E * (modM M (C i).E)ᵀ) from rfl,
      blockDiagonal'_sub, blockDiagonal'_smul, blockDiagonal'_smul, blockDiagonal'_one]

/-- **Lemma B** (core composition), decomposed form. -/
theorem composed_isMH (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (hP : IsCoupling b d P)
    (C : ∀ i, CoreData M d (q i))
    (hcong : ∀ i, ((d + q i : ℕ) : ZMod M) = ((∑ i, q i : ℕ) : ZMod M)) :
    IsMH M (composed P C) := by
  refine ⟨composed_pm P hP C, ?_⟩
  have hcard : Fintype.card (Σ i, Fin (q i)) = ∑ i, q i := by simp
  rw [hcard]
  exact composed_gram P hP C hcong

theorem compose_exists (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (hP : IsCoupling b d P)
    (hin : ∀ i, Nonempty (CoreData M d (q i)))
    (hcong : ∀ i, ((d + q i : ℕ) : ZMod M) = ((∑ i, q i : ℕ) : ZMod M)) :
    MHExists M (∑ i, q i) := by
  have := composed_isMH P hP (fun i => (hin i).some) hcong
  have h := mhExists_of_isMH this
  simpa using h

end

end Hadamard128
