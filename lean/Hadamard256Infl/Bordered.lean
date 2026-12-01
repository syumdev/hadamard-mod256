import Hadamard256Infl.RankFour

/-!
# Four-row bordered GS construction (UNIVERSAL256_PROOF §5.2; Round 2: 8396, 19148)

`G` = GS array of four group-developed `±1` words over a finite abelian group (`m = |G|`),
`U = I_4 ⊗ 1_m` (`rep`), `K0 = 2I - J`, `F` = Sylvester order 4, `E = -K0 Fᵀ / 2`:
```
H = [ K0   E Uᵀ ]
    [ U F   G   ]
```
If the combined autocorrelation is `≡ -4` at every nonzero shift and the word sums are
`≡ (2, 0, 0, 0)` (mod 256), then `H Hᵀ ≡ 4(m+1) I (mod 256)`: the corner gives `4I + 4mI`,
the cross block is `(K0 Fᵀ + 2E) Uᵀ = 0`, the lower block is `4 (I ⊗ J) + G Gᵀ`.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def K0 : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, -1, -1; -1, 1, -1, -1; -1, -1, 1, -1; -1, -1, -1, 1]
def F4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]
def E4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, -1, -1; 1, 1, -1, 1; 1, -1, 1, 1; 1, 1, 1, -1]

/-- The bordered array. -/
def bordered (w : Fin 4 → G → ℤ) : Matrix (Fin 4 ⊕ (Fin 4 × G)) (Fin 4 ⊕ (Fin 4 × G)) ℤ :=
  fromBlocks K0 (E4 * (rep ℤ (Fin 4) G)ᵀ) (rep ℤ (Fin 4) G * F4) (patch4 w)

lemma K0_gram : K0 * K0ᵀ = (4 : ℤ) • 1 := by decide
lemma E4_gram : E4 * E4ᵀ = (4 : ℤ) • 1 := by decide
lemma F4_gram : F4 * F4ᵀ = (4 : ℤ) • 1 := by decide
lemma cross4 : K0 * F4ᵀ + 2 • E4 = 0 := by decide

theorem bordered_isMH (w : Fin 4 → G → ℤ) (hw : ∀ k z, w k z = 1 ∨ w k z = -1)
    (hcorr : ∀ u : G, u ≠ 0 → ((corrW w u : ℤ) : ZMod 256) = -4)
    (hsum : ∀ k, ((∑ z, w k z : ℤ) : ZMod 256) = if k = 0 then 2 else 0) :
    IsMH 256 (bordered w) := by
  have hcorr0 : (corrW w 0 : ℤ) = 4 * Fintype.card G := by
    simp only [corrW, xcorr, zero_add]
    have : ∀ k z, w k z * w k z = 1 := by
      intro k z; rcases hw k z with h | h <;> simp [h]
    simp [this]
  have pK : ∀ i j, K0 i j = 1 ∨ K0 i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [K0]
  have pE : ∀ i j, E4 i j = 1 ∨ E4 i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [E4]
  have pF : ∀ i j, F4 i j = 1 ∨ F4 i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [F4]
  refine ⟨?_, ?_⟩
  · rintro (i | ⟨i, x⟩) (j | ⟨j, y⟩)
    · exact pK i j
    · simp only [bordered, fromBlocks_apply₁₂]; rw [mul_repT_apply]; exact pE i j
    · simp only [bordered, fromBlocks_apply₂₁]; rw [rep_mul_apply]; exact pF i j
    · exact patch4_pm w hw _ _
  -- Gram matrix, entrywise in ZMod 256
  have hGU : modM 256 (patch4 w) * rep (ZMod 256) (Fin 4) G = (2 : ZMod 256) • rep (ZMod 256) (Fin 4) G := by
    refine Matrix.ext fun ⟨p, x⟩ q => ?_
    rw [mul_rep_apply]
    simp only [modM, map_apply, Int.coe_castRingHom, Matrix.smul_apply, rep, of_apply, smul_eq_mul]
    rw [← Int.cast_sum, rowsum_patch4]
    push_cast
    have h := hsum (widx p q)
    push_cast at h
    rw [h]
    fin_cases p <;> fin_cases q <;> simp [widx, cornerA4]
  have hGG : ∀ p q x y, (modM 256 (patch4 w) * (modM 256 (patch4 w))ᵀ) (p, x) (q, y) =
      if p = q then (if x = y then (4 * Fintype.card G : ZMod 256) else -4) else 0 := by
    intro p q x y
    rw [modM_patch4, gs_gram_gen (circulant fun z => (w 0 z : ZMod 256)) (circulant fun z => (w 1 z : ZMod 256))
      (circulant fun z => (w 2 z : ZMod 256)) (circulant fun z => (w 3 z : ZMod 256))
      (rev (ZMod 256) G) _ rev_mul_rev rev_transpose (circ_mul_rev _) (circ_mul_rev _)
      (circ_mul_rev _) (circ_mul_rev _) (circ_set_comm _ _ _ _) rfl]
    split_ifs with hpq hxy
    · subst hxy
      simp only [Matrix.add_apply, circ_mul_circT_apply]
      have := congrArg (fun z : ℤ => (z : ZMod 256)) hcorr0
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      push_cast at this
      simp only [xcorr, sub_self]; rw [this]
    · simp only [Matrix.add_apply, circ_mul_circT_apply]
      have := hcorr (x - y) (sub_ne_zero.mpr hxy)
      simp only [corrW, xcorr, Fin.sum_univ_four] at this
      push_cast at this
      simp only [xcorr]; rw [this]
    · rfl
  have hK0 : modM 256 K0 * (modM 256 K0)ᵀ = (4 : ZMod 256) • 1 := by
    rw [← modM_transpose, ← modM_mul]; decide
  have hE4 : modM 256 E4 * (modM 256 E4)ᵀ = (4 : ZMod 256) • 1 := by
    rw [← modM_transpose, ← modM_mul]; decide
  have hF4 : modM 256 F4 * (modM 256 F4)ᵀ = (4 : ZMod 256) • 1 := by
    rw [← modM_transpose, ← modM_mul]; decide
  have h0 : modM 256 K0 * (modM 256 F4)ᵀ + (2 : ZMod 256) • modM 256 E4 = 0 := by
    rw [← modM_transpose, ← modM_mul]; decide
  have h0T : modM 256 F4 * (modM 256 K0)ᵀ + (2 : ZMod 256) • (modM 256 E4)ᵀ = 0 := by
    rw [← modM_transpose, ← modM_transpose, ← modM_mul]; decide
  have hGUt : (rep (ZMod 256) (Fin 4) G)ᵀ * (modM 256 (patch4 w))ᵀ =
      (2 : ZMod 256) • (rep (ZMod 256) (Fin 4) G)ᵀ := by
    rw [← transpose_mul, hGU, transpose_smul]
  have card : (Fintype.card (Fin 4 ⊕ Fin 4 × G) : ZMod 256) = 4 + 4 * Fintype.card G := by
    simp [Fintype.card_sum, Fintype.card_prod]
  set R := rep (ZMod 256) (Fin 4) G
  show modM 256 (bordered w) * (modM 256 (bordered w))ᵀ = _
  rw [card, bordered, modM_fromBlocks, modM_mul, modM_mul, modM_transpose, modM_rep,
    fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, smul_zero]
  congr 1
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R, repT_rep,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hK0, hE4, smul_smul, ← add_smul]
    congr 1; ring
  · rw [transpose_mul, Matrix.mul_assoc (modM 256 E4), hGUt, Matrix.mul_smul,
      ← Matrix.mul_assoc (modM 256 K0), ← Matrix.smul_mul, ← Matrix.add_mul, h0, Matrix.zero_mul]
  · rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc (modM 256 (patch4 w)), hGU,
      Matrix.smul_mul, Matrix.mul_assoc R, ← Matrix.mul_smul, ← Matrix.mul_add, h0T, Matrix.mul_zero,
      smul_zero]
  · refine Matrix.ext fun ⟨p, x⟩ ⟨q, y⟩ => ?_
    rw [Matrix.add_apply, hGG, transpose_mul, Matrix.mul_assoc R, ← Matrix.mul_assoc (modM 256 F4),
      ← Matrix.mul_assoc, rep_mid_apply, hF4]
    simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    · simp [hpq]

end Hadamard256
