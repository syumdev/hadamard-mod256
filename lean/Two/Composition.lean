import Two.Basic
import Hadamard128.Induction

/-!
# Two-sided core composition (addendum §4)

With `A = Hd d` (`d ∈ {1,2}`, `A` symmetric, `A A = d I`) and `U = I_b ⊗ A`, the transformed
coupling `Q = Qof b d P` is defined entrywise by exact integer division
`Q = (U Pᵀ U) / d`; we prove `d • Q = U Pᵀ U` (`Qof_smul`, integer divisibility, for `d = 2`
by enumerating the possible `2 × 2` blocks), that `Q` is again a coupling (`Qof_isCoupling`:
zero diagonal blocks, signed-unit rows off the diagonal, `Qᵀ = -Q`, `Q Qᵀ = (b-1) I` exactly over
`ℤ`, using `Pᵀ P = P Pᵀ` which follows from skewness), and that `Q U = U Pᵀ` (`Qof_mul_U`).

`composed_transpose`: the transpose of the composition of seeds `C` with `P` is the composition
of the transposed seeds `C'` with `Q`.  Hence (`composed_isMH2`) the composed matrix is two-sided
whenever all seeds are.  Signed row/column permutations preserve both Grams, so normalization
(`coreData2_of_MH2`) goes through unchanged.  Induction and the Sylvester tensor step follow.
-/

open Matrix

namespace Hadamard128

/-! ### Signed units on `Fin d`, decidably -/

/-- Decidable form of `SignedUnit` on `Fin d`. -/
def SU (d : ℕ) (v : Fin d → ℤ) : Prop :=
  ∃ c : Fin d, (v c = 1 ∨ v c = -1) ∧ ∀ c', c' ≠ c → v c' = 0

instance (d : ℕ) (v : Fin d → ℤ) : Decidable (SU d v) := by unfold SU; infer_instance

lemma su_of_signedUnit {d : ℕ} {v : Fin d → ℤ} (h : SignedUnit v) : SU d v := by
  obtain ⟨c, s, hs, hv⟩ := h
  refine ⟨c, by rw [hv]; simpa using hs, fun c' hc' => by rw [hv, if_neg hc']⟩

lemma signedUnit_of_su {d : ℕ} {v : Fin d → ℤ} (h : SU d v) : SignedUnit v := by
  obtain ⟨c, hs, hz⟩ := h
  refine ⟨c, v c, hs, fun c' => ?_⟩
  by_cases e : c' = c
  · subst e; simp
  · rw [if_neg e]; exact hz c' e

lemma su2_cases (v : Fin 2 → ℤ) (h : SU 2 v) :
    v = ![1, 0] ∨ v = ![-1, 0] ∨ v = ![0, 1] ∨ v = ![0, -1] := by
  obtain ⟨c, hs, hz⟩ := h
  fin_cases c
  · have h1 := hz 1 (by decide)
    rcases hs with h0 | h0
    · left; funext i; fin_cases i <;> simp_all
    · right; left; funext i; fin_cases i <;> simp_all
  · have h0 := hz 0 (by decide)
    rcases hs with h1 | h1
    · right; right; left; funext i; fin_cases i <;> simp_all
    · right; right; right; funext i; fin_cases i <;> simp_all

lemma su1_cases (v : Fin 1 → ℤ) (h : SU 1 v) : v = ![1] ∨ v = ![-1] := by
  obtain ⟨c, hs, -⟩ := h
  fin_cases c
  rcases hs with h0 | h0
  · left; funext i; fin_cases i; simpa using h0
  · right; funext i; fin_cases i; simpa using h0

lemma Hd_transpose (d : ℕ) : (Hd d)ᵀ = Hd d := by
  ext a c; simp only [transpose_apply, Hd]; congr 1; exact propext and_comm

/-- The block lemma: for a `d × d` block `X` with signed-unit rows, `d ∣ A Xᵀ A` entrywise and
the rows of `(A Xᵀ A) / d` are signed units. -/
lemma blk_lemma {d : ℕ} (hd : d = 1 ∨ d = 2) (X : Matrix (Fin d) (Fin d) ℤ)
    (hX : ∀ c, SU d (X c)) :
    (∀ c c', (d : ℤ) ∣ (Hd d * Xᵀ * Hd d) c c') ∧
      ∀ c, SU d (fun c' => (Hd d * Xᵀ * Hd d) c c' / d) := by
  rcases hd with rfl | rfl
  · have hX' : X = Matrix.of ![X 0] := by ext i j; fin_cases i; rfl
    rcases su1_cases _ (hX 0) with e0 | e0 <;> rw [hX', e0] <;> decide
  · have hX' : X = Matrix.of ![X 0, X 1] := by ext i j; fin_cases i <;> rfl
    rcases su2_cases _ (hX 0) with e0 | e0 | e0 | e0 <;>
      rcases su2_cases _ (hX 1) with e1 | e1 | e1 | e1 <;> rw [hX', e0, e1] <;> decide

lemma Hd_sq {d : ℕ} (hd : d = 1 ∨ d = 2) : Hd d * Hd d = (d : ℤ) • 1 := by
  have := Hd_gram hd; rwa [Hd_transpose] at this

/-! ### The transformed coupling -/

section Q
variable {b d : ℕ}

/-- `U = I_b ⊗ Hd d`. -/
def Ud (b d : ℕ) : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ := blockDiagonal' fun _ => Hd d

/-- The transformed coupling `Q = (U Pᵀ U) / d` (exact integer division, see `Qof_smul`). -/
def Qof (b d : ℕ) (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) :
    Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ :=
  fun x y => (Ud b d * Pᵀ * Ud b d) x y / (d : ℤ)

/-- Block `(j, i)` of `P`. -/
def blk (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (j i : Fin b) :
    Matrix (Fin d) (Fin d) ℤ := fun a a' => P ⟨j, a⟩ ⟨i, a'⟩

lemma UPU_apply (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (i j : Fin b) (c c' : Fin d) :
    (Ud b d * Pᵀ * Ud b d) ⟨i, c⟩ ⟨j, c'⟩ = (Hd d * (blk P j i)ᵀ * Hd d) c c' := by
  rw [Ud, mul_bd_apply]
  simp only [bd_mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, blk]

lemma Ud_sq (hd : d = 1 ∨ d = 2) : Ud b d * Ud b d = (d : ℤ) • 1 := by
  rw [Ud, ← blockDiagonal'_mul, Hd_sq hd]
  rw [show (fun _ : Fin b => (d : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ))
      = (d : ℤ) • (1 : ∀ _ : Fin b, Matrix (Fin d) (Fin d) ℤ) from rfl,
    blockDiagonal'_smul, blockDiagonal'_one]

lemma Ud_transpose : (Ud b d)ᵀ = Ud b d := by
  rw [Ud, blockDiagonal'_transpose]; simp only [Hd_transpose]

variable {P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ}

lemma blk_su (hP : IsCoupling b d P) {j i : Fin b} (h : j ≠ i) (c : Fin d) : SU d (blk P j i c) :=
  su_of_signedUnit (hP.off_row j i h c)

lemma blk_diag (hP : IsCoupling b d P) (i : Fin b) : blk P i i = 0 := by
  ext a a'; exact hP.diag_zero i a a'

/-- `d • Q = U Pᵀ U` exactly over `ℤ`. -/
lemma Qof_smul (hd : d = 1 ∨ d = 2) (hP : IsCoupling b d P) :
    (d : ℤ) • Qof b d P = Ud b d * Pᵀ * Ud b d := by
  ext ⟨i, c⟩ ⟨j, c'⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Qof]
  apply Int.mul_ediv_cancel'
  rw [UPU_apply]
  by_cases hij : j = i
  · subst hij; rw [blk_diag hP]; simp
  · exact (blk_lemma hd _ (blk_su hP hij)).1 c c'

lemma d_ne_zero (hd : d = 1 ∨ d = 2) : (d : ℤ) ≠ 0 := by rcases hd with rfl | rfl <;> norm_num

lemma smul_cancel' {ι κ : Type*} (c : ℤ) (hc : c ≠ 0) {X Y : Matrix ι κ ℤ}
    (h : c • X = c • Y) : X = Y := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hc this

lemma smul_cancel {ι κ : Type*} (hd : d = 1 ∨ d = 2) {X Y : Matrix ι κ ℤ}
    (h : (d : ℤ) • X = (d : ℤ) • Y) : X = Y := smul_cancel' _ (d_ne_zero hd) h

lemma PtP (hP : IsCoupling b d P) : Pᵀ * P = ((b : ℤ) - 1) • 1 := by
  rw [← hP.orth, hP.skew, Matrix.neg_mul, Matrix.mul_neg]

lemma Qof_mul_U (hd : d = 1 ∨ d = 2) (hP : IsCoupling b d P) :
    Qof b d P * Ud b d = Ud b d * Pᵀ := by
  apply smul_cancel hd
  rw [← Matrix.smul_mul, Qof_smul hd hP, Matrix.mul_assoc, Ud_sq hd, Matrix.mul_smul,
    Matrix.mul_one]

theorem Qof_isCoupling (hd : d = 1 ∨ d = 2) (hP : IsCoupling b d P) : IsCoupling b d (Qof b d P) := by
  have hQ := Qof_smul hd hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply smul_cancel hd
    rw [← transpose_smul, hQ, smul_neg, hQ, transpose_mul, transpose_mul, transpose_transpose,
      Ud_transpose, hP.skew]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  · apply smul_cancel' ((d : ℤ) * d) (mul_ne_zero (d_ne_zero hd) (d_ne_zero hd))
    calc ((d : ℤ) * d) • (Qof b d P * (Qof b d P)ᵀ)
        = ((d : ℤ) • Qof b d P) * ((d : ℤ) • Qof b d P)ᵀ := by
          rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (Ud b d * Pᵀ * Ud b d) * (Ud b d * Pᵀ * Ud b d)ᵀ := by rw [hQ]
      _ = Ud b d * (Pᵀ * (Ud b d * Ud b d) * P) * Ud b d := by
          simp only [transpose_mul, transpose_transpose, Ud_transpose, Matrix.mul_assoc]
      _ = ((d : ℤ) * d) • (((b : ℤ) - 1) • 1) := by
          rw [Ud_sq hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, PtP hP]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Ud_sq hd,
            smul_smul]
          congr 1; ring
  · intro i c c'
    simp only [Qof, UPU_apply, blk_diag hP]; simp
  · intro i j hij c
    apply signedUnit_of_su
    have := (blk_lemma hd _ (blk_su hP (Ne.symm hij))).2 c
    simpa only [Qof, UPU_apply] using this

end Q

/-! ### Two-sided core data -/

/-- Core data of a seed together with the core data of its transpose, linked by
`D' = Dᵀ`, `B' = (E A)ᵀ` and `B = (E' A)ᵀ`. -/
structure CoreData2 (M d q : ℕ) where
  c : CoreData M d q
  t : CoreData M d q
  hD : t.D = c.Dᵀ
  hB : t.B = (c.E * Hd d)ᵀ
  hB' : c.B = (t.E * Hd d)ᵀ

section compose
variable {M b d : ℕ} {q : Fin b → ℕ}

/-- **Transposition identity**: `(composed P C)ᵀ = composed Q C'`. -/
theorem composed_transpose (hd : d = 1 ∨ d = 2)
    (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (hP : IsCoupling b d P)
    (C : ∀ i, CoreData2 M d (q i)) :
    (composed P (fun i => (C i).c))ᵀ = composed (Qof b d P) (fun i => (C i).t) := by
  have hBt : blockDiagonal' (fun i => (C i).t.B) = Ud b d * blockDiagonal' (fun i => ((C i).c.E)ᵀ) := by
    rw [Ud, ← blockDiagonal'_mul]
    congr 1; funext i
    rw [(C i).hB, transpose_mul, Hd_transpose]
  have hBc : (blockDiagonal' (fun i => (C i).c.B))ᵀ = blockDiagonal' (fun i => (C i).t.E) * Ud b d := by
    rw [Ud, ← blockDiagonal'_mul, blockDiagonal'_transpose]
    congr 1; funext i
    rw [(C i).hB', transpose_transpose]
  have hDt : blockDiagonal' (fun i => (C i).t.D) = (blockDiagonal' (fun i => (C i).c.D))ᵀ := by
    rw [blockDiagonal'_transpose]; congr 1; funext i; exact (C i).hD
  simp only [composed]
  rw [transpose_add, transpose_mul, transpose_mul, hBc, hDt, hBt, blockDiagonal'_transpose
    (fun i => (C i).c.E)]
  congr 1
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, ← Qof_mul_U hd hP, Matrix.mul_assoc]

theorem composed_isMH2 (hd : d = 1 ∨ d = 2)
    (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (hP : IsCoupling b d P)
    (C : ∀ i, CoreData2 M d (q i))
    (hcong : ∀ i, ((d + q i : ℕ) : ZMod M) = ((∑ i, q i : ℕ) : ZMod M)) :
    IsMH2 M (composed P (fun i => (C i).c)) := by
  refine ⟨composed_isMH P hP _ hcong, ?_⟩
  rw [composed_transpose hd P hP C]
  exact composed_isMH _ (Qof_isCoupling hd hP) _ hcong

theorem compose2_exists (hd : d = 1 ∨ d = 2)
    (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (hP : IsCoupling b d P)
    (hin : ∀ i, Nonempty (CoreData2 M d (q i)))
    (hcong : ∀ i, ((d + q i : ℕ) : ZMod M) = ((∑ i, q i : ℕ) : ZMod M)) :
    MH2Exists M (∑ i, q i) := by
  have h := mh2Exists_of_isMH2 (composed_isMH2 hd P hP (fun i => (hin i).some) hcong)
  simpa using h

end compose

/-! ### Normalization, two-sided -/

section normalize

/-- Explicit core data of a normalized seed `G` (same construction as
`coreData_of_normalized`, but as a definition so that its fields can be compared). -/
lemma core_facts {M d q : ℕ} (hd : d = 1 ∨ d = 2)
    {G : Matrix (Fin (d + q)) (Fin (d + q)) ℤ} (hG : IsMH M G)
    (hTL : ∀ a c : Fin d, G (Fin.castAdd q a) (Fin.castAdd q c) = Hd d a c) :
    let G' := G.submatrix finSumFinEquiv finSumFinEquiv
    let E : Matrix (Fin q) (Fin d) ℤ := fun x c => (∑ a', G'.toBlocks₂₁ x a' * Hd d a' c) / d
    E * Hd d = G'.toBlocks₂₁ ∧ (∀ x, SignedUnit (E x)) ∧
    modM M G'.toBlocks₁₂ * (modM M G'.toBlocks₁₂)ᵀ = (q : ZMod M) • 1 ∧
    modM M G'.toBlocks₂₂ * (modM M G'.toBlocks₁₂)ᵀ = -((d : ZMod M) • modM M E) ∧
    modM M G'.toBlocks₂₂ * (modM M G'.toBlocks₂₂)ᵀ
      = ((d + q : ℕ) : ZMod M) • 1 - (d : ZMod M) • (modM M E * (modM M E)ᵀ) := by
  intro G' E
  have hG' : IsMH M G' := hG.submatrix finSumFinEquiv finSumFinEquiv
  set A := G'.toBlocks₁₁
  set B := G'.toBlocks₁₂
  set C := G'.toBlocks₂₁
  set D := G'.toBlocks₂₂
  have hA : A = Hd d := by ext a c; exact hTL a c
  have hCpm : ∀ x a, C x a = 1 ∨ C x a = -1 := fun x a => hG'.pm _ _
  have hEA : E * Hd d = C := by
    ext x c; exact (row_split hd (C x) (hCpm x)).1 c
  have hEu : ∀ x, SignedUnit (E x) := fun x => (row_split hd (C x) (hCpm x)).2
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
  refine ⟨hEA, hEu, ?_, ?_, ?_⟩
  · rw [hHd] at g11
    rw [eq_sub_of_add_eq' g11]
    push_cast
    rw [← sub_smul]; congr 1; ring
  · rw [hC, smul_zero, Matrix.mul_assoc, hHd, Matrix.mul_smul, Matrix.mul_one] at g21
    exact eq_neg_of_add_eq_zero_right g21
  · rw [hC, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (modM M (Hd d)), hHd,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul] at g22
    rw [eq_sub_of_add_eq' g22]

/-- The explicit core data. -/
noncomputable def coreOf {M d q : ℕ} (hd : d = 1 ∨ d = 2)
    (G : Matrix (Fin (d + q)) (Fin (d + q)) ℤ) (hG : IsMH M G)
    (hTL : ∀ a c : Fin d, G (Fin.castAdd q a) (Fin.castAdd q c) = Hd d a c) : CoreData M d q :=
  have hf := core_facts hd hG hTL
  { B := (G.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₂
    D := (G.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂
    E := fun x c => (∑ a', (G.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ x a' * Hd d a' c) / d
    B_pm := fun a x => hG.pm _ _
    D_pm := fun x y => hG.pm _ _
    E_row := hf.2.1
    hBB := hf.2.2.1
    hDB := hf.2.2.2.1
    hDD := hf.2.2.2.2 }

lemma coreOf_EA {M d q : ℕ} (hd : d = 1 ∨ d = 2)
    (G : Matrix (Fin (d + q)) (Fin (d + q)) ℤ) (hG : IsMH M G)
    (hTL : ∀ a c : Fin d, G (Fin.castAdd q a) (Fin.castAdd q c) = Hd d a c) :
    (coreOf hd G hG hTL).E * Hd d = (G.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ :=
  (core_facts hd hG hTL).1

/-- Two-sided extraction from a normalized two-sided seed. -/
noncomputable def coreOf2 {M d q : ℕ} (hd : d = 1 ∨ d = 2)
    (G : Matrix (Fin (d + q)) (Fin (d + q)) ℤ) (hG : IsMH2 M G)
    (hTL : ∀ a c : Fin d, G (Fin.castAdd q a) (Fin.castAdd q c) = Hd d a c) : CoreData2 M d q :=
  have hTL' : ∀ a c : Fin d, Gᵀ (Fin.castAdd q a) (Fin.castAdd q c) = Hd d a c := by
    intro a c
    have := congrFun (congrFun (Hd_transpose d) a) c
    rw [transpose_apply] at this
    rw [transpose_apply, hTL, this]
  { c := coreOf hd G hG.1 hTL
    t := coreOf hd Gᵀ hG.2 hTL'
    hD := by ext x y; rfl
    hB := by
      rw [coreOf_EA]; ext x y; rfl
    hB' := by
      rw [coreOf_EA]; ext x y; rfl }

lemma normalize_first2 {M n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsMH2 M H) (o : Fin n) :
    ∃ G : Matrix (Fin n) (Fin n) ℤ, IsMH2 M G ∧ (∀ j, G o j = 1) ∧ (∀ i, G i o = 1) := by
  have ht : ∀ j, H o j * H o o = 1 ∨ H o j * H o o = -1 := by
    intro j; rcases hH.1.pm o j with h1 | h1 <;> rcases hH.1.pm o o with h2 | h2 <;> simp [h1, h2]
  refine ⟨_, hH.signs (fun i => H i o) (fun j => H o j * H o o) (fun i => hH.1.pm i o) ht, ?_, ?_⟩
  · intro j
    simp only [mul_diagonal, diagonal_mul]
    linear_combination (H o o * H o o) * (sq_of_pm (hH.1.pm o j)) + sq_of_pm (hH.1.pm o o)
  · intro i
    simp only [mul_diagonal, diagonal_mul]
    linear_combination (H o o * H o o) * (sq_of_pm (hH.1.pm i o)) + sq_of_pm (hH.1.pm o o)

lemma normalize_two2 {M n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : IsMH2 M G) (o1 o2 : Fin n)
    (hne : o1 ≠ o2) (hrow : ∀ j, G o1 j = 1) (hcol : ∀ i, G i o1 = 1) (hnz : (n : ZMod M) ≠ 0) :
    ∃ G' : Matrix (Fin n) (Fin n) ℤ, IsMH2 M G' ∧ G' o1 o1 = 1 ∧ G' o1 o2 = 1 ∧ G' o2 o1 = 1 ∧
      G' o2 o2 = -1 := by
  obtain ⟨k, hk⟩ : ∃ k, G o2 k = -1 := by
    by_contra hall
    push_neg at hall
    have hall' : ∀ k, G o2 k = 1 := fun k => (hG.1.pm o2 k).resolve_right (hall k)
    have h := congrFun (congrFun hG.1.gram o1) o2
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

/-- **Two-sided normalization**: any two-sided `MH_M(d+q)` yields two-sided core data. -/
theorem coreData2_of_MH2 {M d q : ℕ} (hd : d = 1 ∨ d = 2) (h : MH2Exists M (d + q))
    (hnz : d = 2 → ((d + q : ℕ) : ZMod M) ≠ 0) : Nonempty (CoreData2 M d q) := by
  obtain ⟨H, hH⟩ := h
  rcases hd with rfl | rfl
  · obtain ⟨G, hG, hrow, -⟩ := normalize_first2 hH (Fin.castAdd q 0)
    refine ⟨coreOf2 (Or.inl rfl) G hG fun a c => ?_⟩
    fin_cases a; fin_cases c; simp [Hd, hrow]
  · obtain ⟨G, hG, hrow, hcol⟩ := normalize_first2 hH (Fin.castAdd q 0)
    obtain ⟨G', hG', h00, h01, h10, h11⟩ :=
      normalize_two2 hG (Fin.castAdd q 0) (Fin.castAdd q 1) (by simp [Fin.ext_iff]) hrow hcol (hnz rfl)
    refine ⟨coreOf2 (Or.inr rfl) G' hG' fun a c => ?_⟩
    fin_cases a <;> fin_cases c <;> simp [Hd, h00, h01, h10, h11]

end normalize

/-! ### Induction and tensor, two-sided -/

theorem compose_from_inputs2 {M b d : ℕ} (hd : d = 1 ∨ d = 2)
    (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) (hP : IsCoupling b d P)
    (n : Fin b → ℕ) (hn : ∀ i, d ≤ n i) (hin : ∀ i, MH2Exists M (n i))
    (hcong : ∀ i, (n i : ZMod M) = ((∑ i, (n i - d) : ℕ) : ZMod M))
    (hnz : d = 2 → ∀ i, (n i : ZMod M) ≠ 0) :
    MH2Exists M (∑ i, (n i - d)) := by
  have hdq : ∀ i, d + (n i - d) = n i := fun i => by have := hn i; omega
  refine compose2_exists (q := fun i => n i - d) hd P hP (fun i => coreData2_of_MH2 hd ?_ ?_) ?_
  · rw [hdq]; exact hin i
  · rw [hdq]; exact fun h2 => hnz h2 i
  · intro i; rw [hdq]; exact hcong i

lemma compose_step2 {M a : ℕ} (r : ResidueRule M a) (K j : ℕ) (hj : j ≤ r.b) (hK : (K : ZMod M) = 0)
    (ha : MH2Exists M a) (haK : 0 < j → MH2Exists M (a + K)) :
    MH2Exists M (r.b * (a - r.d) + K * j) := by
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
  refine compose_from_inputs2 r.hd r.P r.hP n (fun i => by have := r.hda; simp only [n]; omega)
    (fun i => ?_) (fun i => ?_) (fun _ i => by rw [hna]; exact r.a_nz)
  · simp only [n]; split_ifs with h
    · exact haK (by omega)
    · simpa using ha
  · rw [hna, hsum]; push_cast; rw [← Nat.cast_mul, hT, hK]; simp

/-- **Two-sided residue induction.** -/
theorem residue_induction2 {M a : ℕ} (r : ResidueRule M a)
    (hF : ∀ j < r.h, MH2Exists M (a + M * j)) : ∀ k, MH2Exists M (a + M * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have h0 : MH2Exists M a := by simpa using hF 0 r.h_pos
  by_cases hk : k < r.h
  · exact hF k hk
  push_neg at hk
  by_cases hj : k - r.h < r.h
  · have := compose_step2 r M (k - r.h) (by have := r.h_le; omega) (by simp) h0
      (fun hpos => by simpa using ih 1 (by omega))
    rw [r.hT] at this
    convert this using 1
    rw [mul_comm M (k - r.h)]; zify [hk]; ring
  · have := compose_step2 r (M * (k - r.h)) 1 (by have := r.h_le; have := r.h_pos; omega)
      (by simp) h0 (fun _ => ih (k - r.h) (by have := r.h_pos; omega))
    rw [r.hT] at this
    convert this using 1
    zify [hk]; ring

open scoped Kronecker

theorem IsMH2.kronecker_Hd2 {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℤ} (hH : IsMH2 M H) : IsMH2 M (H ⊗ₖ Hd 2) := by
  have h2 : Hd 2 * (Hd 2)ᵀ = (Fintype.card (Fin 2) : ℤ) • 1 := by
    rw [Fintype.card_fin]; exact Hd_gram (Or.inr rfl)
  have hpm : IsPM (Hd 2) := by intro a c; fin_cases a <;> fin_cases c <;> simp [Hd]
  refine ⟨hH.1.kronecker hpm h2, ?_⟩
  rw [← kroneckerMap_transpose, Hd_transpose]
  exact hH.2.kronecker hpm h2

theorem mh2Exists_double {M n : ℕ} (h : MH2Exists M n) : MH2Exists M (2 * n) := by
  obtain ⟨H, hH⟩ := h
  have := mh2Exists_of_isMH2 hH.kronecker_Hd2
  simpa [Fintype.card_prod, mul_comm] using this

/-- **Two-sided Sylvester tensor step**: `MH2_M(n)` gives `MH2_M(2^s n)`. -/
theorem mh2Exists_pow_two_mul {M n : ℕ} (h : MH2Exists M n) (s : ℕ) : MH2Exists M (2 ^ s * n) := by
  induction s with
  | zero => simpa using h
  | succ s ih => rw [pow_succ, mul_comm (2 ^ s) 2, mul_assoc]; exact mh2Exists_double ih

end Hadamard128
