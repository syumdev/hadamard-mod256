import Hadamard128.Composition

/-!
# Normalization of modular inputs (Lemma B, input side)

From any `MH_M(d+q)` with `d ∈ {1,2}` (and `d+q ≢ 0 (mod M)` when `d = 2`) we extract the
decomposed form `CoreData M d q` used by Lemma B.  Steps: sign-normalize the first row and
column; for `d = 2` find a `-1` in row 1 (it exists since `n ≢ 0`) and swap it into column 1;
split off the top-left `d × d` block `Hd d`; set `E := C Hd / d`, an exact integer division.
-/

open Matrix

namespace Hadamard128

lemma sq_of_pm {x : ℤ} (h : x = 1 ∨ x = -1) : x * x = 1 := by rcases h with rfl | rfl <;> norm_num

lemma normalize_first {M n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsMH M H) (o : Fin n) :
    ∃ G : Matrix (Fin n) (Fin n) ℤ, IsMH M G ∧ (∀ j, G o j = 1) ∧ (∀ i, G i o = 1) := by
  have ht : ∀ j, H o j * H o o = 1 ∨ H o j * H o o = -1 := by
    intro j; rcases hH.pm o j with h1 | h1 <;> rcases hH.pm o o with h2 | h2 <;> simp [h1, h2]
  refine ⟨_, hH.signs (fun i => H i o) (fun j => H o j * H o o) (fun i => hH.pm i o) ht, ?_, ?_⟩
  · intro j
    simp only [mul_diagonal, diagonal_mul]
    have := sq_of_pm (hH.pm o o); have := sq_of_pm (hH.pm o j)
    linear_combination (H o o * H o o) * (sq_of_pm (hH.pm o j)) + sq_of_pm (hH.pm o o)
  · intro i
    simp only [mul_diagonal, diagonal_mul]
    linear_combination (H o o * H o o) * (sq_of_pm (hH.pm i o)) + sq_of_pm (hH.pm o o)

lemma normalize_two {M n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : IsMH M G) (o1 o2 : Fin n)
    (hne : o1 ≠ o2) (hrow : ∀ j, G o1 j = 1) (hcol : ∀ i, G i o1 = 1) (hnz : (n : ZMod M) ≠ 0) :
    ∃ G' : Matrix (Fin n) (Fin n) ℤ, IsMH M G' ∧ G' o1 o1 = 1 ∧ G' o1 o2 = 1 ∧ G' o2 o1 = 1 ∧
      G' o2 o2 = -1 := by
  obtain ⟨k, hk⟩ : ∃ k, G o2 k = -1 := by
    by_contra hall
    push_neg at hall
    have hall' : ∀ k, G o2 k = 1 := fun k => (hG.pm o2 k).resolve_right (hall k)
    have h := congrFun (congrFun hG.gram o1) o2
    rw [Matrix.smul_apply, one_apply_ne hne, smul_zero, Matrix.mul_apply] at h
    simp only [modM, map_apply, transpose_apply, hrow, hall', Int.coe_castRingHom, Int.cast_one,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact hnz h
  have hko : k ≠ o1 := by intro h; subst h; rw [hcol] at hk; norm_num at hk
  refine ⟨G.submatrix id (Equiv.swap o2 k), hG.submatrix (Equiv.refl _) (Equiv.swap o2 k), ?_, ?_, ?_, ?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne hne hko.symm, hrow]
  · simp [hrow]
  · simp [Equiv.swap_apply_of_ne_of_ne hne hko.symm, hcol]
  · simp [hk]

/-- The normalized top-left block: `[1]` for `d = 1`, `[[1,1],[1,-1]]` for `d = 2`. -/
def Hd (d : ℕ) : Matrix (Fin d) (Fin d) ℤ := fun a c => if (a : ℕ) = 1 ∧ (c : ℕ) = 1 then -1 else 1

lemma Hd_gram {d : ℕ} (hd : d = 1 ∨ d = 2) : Hd d * (Hd d)ᵀ = (d : ℤ) • 1 := by
  rcases hd with rfl | rfl <;> ext a c <;> fin_cases a <;> fin_cases c <;>
    simp [Hd, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Row-level fact behind `E := C Hd / d`: exact division, `E Hd = C`, rows of `E` signed unit. -/
lemma row_split {d : ℕ} (hd : d = 1 ∨ d = 2) (v : Fin d → ℤ) (hv : ∀ a, v a = 1 ∨ v a = -1) :
    (∀ c, ∑ a, ((∑ a', v a' * Hd d a' a) / d) * Hd d a c = v c) ∧
      SignedUnit (fun c => (∑ a', v a' * Hd d a' c) / d) := by
  rcases hd with rfl | rfl
  · rcases hv 0 with h0 | h0
    · refine ⟨fun c => by fin_cases c; simp [Hd, h0], 0, 1, by simp, fun c => ?_⟩
      fin_cases c; simp [Hd, h0]
    · refine ⟨fun c => by fin_cases c; simp [Hd, h0], 0, -1, by simp, fun c => ?_⟩
      fin_cases c; simp [Hd, h0]
  · rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1
    · refine ⟨fun c => by fin_cases c <;> simp [Hd, h0, h1, Fin.sum_univ_two], 0, 1, by simp,
        fun c => ?_⟩
      fin_cases c <;> simp [Hd, h0, h1, Fin.sum_univ_two]
    · refine ⟨fun c => by fin_cases c <;> simp [Hd, h0, h1, Fin.sum_univ_two], 1, 1, by simp,
        fun c => ?_⟩
      fin_cases c <;> simp [Hd, h0, h1, Fin.sum_univ_two]
    · refine ⟨fun c => by fin_cases c <;> simp [Hd, h0, h1, Fin.sum_univ_two], 1, -1, by simp,
        fun c => ?_⟩
      fin_cases c <;> simp [Hd, h0, h1, Fin.sum_univ_two]
    · refine ⟨fun c => by fin_cases c <;> simp [Hd, h0, h1, Fin.sum_univ_two], 0, -1, by simp,
        fun c => ?_⟩
      fin_cases c <;> simp [Hd, h0, h1, Fin.sum_univ_two]

/-- Extraction from an input whose top-left `d × d` block is `Hd d`. -/
theorem coreData_of_normalized {M d q : ℕ} (hd : d = 1 ∨ d = 2)
    {G : Matrix (Fin (d + q)) (Fin (d + q)) ℤ} (hG : IsMH M G)
    (hTL : ∀ a c : Fin d, G (Fin.castAdd q a) (Fin.castAdd q c) = Hd d a c) :
    Nonempty (CoreData M d q) := by
  set G' := G.submatrix finSumFinEquiv finSumFinEquiv with hG'def
  have hG' : IsMH M G' := hG.submatrix finSumFinEquiv finSumFinEquiv
  set A := G'.toBlocks₁₁
  set B := G'.toBlocks₁₂
  set C := G'.toBlocks₂₁
  set D := G'.toBlocks₂₂
  have hA : A = Hd d := by ext a c; exact hTL a c
  let E : Matrix (Fin q) (Fin d) ℤ := fun x c => (∑ a', C x a' * Hd d a' c) / d
  have hCpm : ∀ x a, C x a = 1 ∨ C x a = -1 := fun x a => hG'.pm _ _
  have hEA : E * Hd d = C := by
    ext x c; exact (row_split hd (C x) (hCpm x)).1 c
  have hEu : ∀ x, SignedUnit (E x) := fun x => (row_split hd (C x) (hCpm x)).2
  -- block form of the Gram congruence
  have hcard : Fintype.card (Fin d ⊕ Fin q) = d + q := by simp
  have hgram := hG'.gram
  rw [hcard, ← fromBlocks_toBlocks G'] at hgram
  have hmapB : modM M (fromBlocks A B C D) = fromBlocks (modM M A) (modM M B) (modM M C) (modM M D) :=
    fromBlocks_map _ _ _ _ _
  rw [hmapB, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul,
    smul_zero, fromBlocks_inj] at hgram
  obtain ⟨g11, -, g21, g22⟩ := hgram
  have hHd : modM M (Hd d) * (modM M (Hd d))ᵀ = (d : ZMod M) • 1 := by
    rw [← modM_transpose, ← modM_mul, Hd_gram hd, modM_smul_one]; push_cast; rfl
  have hC : modM M C = modM M E * modM M (Hd d) := by rw [← modM_mul, hEA]
  rw [hA] at g11 g21
  refine ⟨{ B := B, D := D, E := E,
            B_pm := fun a x => hG'.pm _ _, D_pm := fun x y => hG'.pm _ _, E_row := hEu,
            hBB := ?_, hDB := ?_, hDD := ?_ }⟩
  · rw [hHd] at g11
    rw [eq_sub_of_add_eq' g11]
    push_cast
    rw [← sub_smul]; congr 1; ring
  · rw [hC, smul_zero, Matrix.mul_assoc, hHd, Matrix.mul_smul, Matrix.mul_one] at g21
    exact eq_neg_of_add_eq_zero_right g21
  · rw [hC, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (modM M (Hd d)), hHd,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul] at g22
    rw [eq_sub_of_add_eq' g22]

/-- **Normalization**: any `MH_M(d+q)` yields core data, provided `d+q ≢ 0 (mod M)` when `d = 2`. -/
theorem coreData_of_MH {M d q : ℕ} (hd : d = 1 ∨ d = 2) (h : MHExists M (d + q))
    (hnz : d = 2 → ((d + q : ℕ) : ZMod M) ≠ 0) : Nonempty (CoreData M d q) := by
  obtain ⟨H, hH⟩ := h
  rcases hd with rfl | rfl
  · obtain ⟨G, hG, hrow, -⟩ := normalize_first hH (Fin.castAdd q 0)
    refine coreData_of_normalized (Or.inl rfl) hG fun a c => ?_
    fin_cases a; fin_cases c; simp [Hd, hrow]
  · obtain ⟨G, hG, hrow, hcol⟩ := normalize_first hH (Fin.castAdd q 0)
    obtain ⟨G', hG', h00, h01, h10, h11⟩ :=
      normalize_two hG (Fin.castAdd q 0) (Fin.castAdd q 1) (by simp [Fin.ext_iff]) hrow hcol (hnz rfl)
    refine coreData_of_normalized (Or.inr rfl) hG' fun a c => ?_
    fin_cases a <;> fin_cases c <;> simp [Hd, h00, h01, h10, h11]

end Hadamard128
