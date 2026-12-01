import Hadamard256Infl.CPatchDict
import Hadamard256Infl.PaleyKit
import Hadamard256Infl.Realify

/-!
# Conference inflation at modulus 128 (UNIVERSAL256_PROOF §5.4, Rounds 9/10)

`IsConf m C`: `C` symmetric, zero diagonal, `±1` off the diagonal, `C Cᵀ ≡ (n - 1) I (mod m)`.

* `conf_corner_select`: symmetric signed principal corner selection keeps `IsConf`.
* `conf_inflate`: Lemma 4 at `m = 128`, `λ = s - 1`, with a symmetric zero-diagonal
  group-circulant patch; the result is again a symmetric conference matrix mod 128.
* `conf_to_mh`: `IsConf 128 C` ⇒ `[[C+I, C-I], [C-I, -C-I]]` is `MH_256` (`conference_realify`).
* `paley_conf_isConf`: the kit Paley conference matrix (q ≡ 1 mod 4, prime) is exact.
* `checkUM` / `hloc_of_checkM`: memoised local check for any modulus and `λ`.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

/-- Symmetric conference matrix modulo `m`. -/
structure IsConf (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ) : Prop where
  symm : Cᵀ = C
  diag : ∀ i, C i i = 0
  off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1
  gram : modM m C * (modM m C)ᵀ = ((Fintype.card ι : ZMod m) - 1) • 1

section general

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conf_to_mh {C : Matrix ι ι ℤ} (h : IsConf 128 C) :
    IsMH 256 (fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) := by
  apply conference_realify C h.symm h.diag h.off
  intro i j
  apply (ZMod.intCast_eq_intCast_iff _ _ 128).mp
  have := congrFun (congrFun h.gram i) j
  rw [← modM_transpose, ← modM_mul] at this
  simp only [modM, map_apply, Int.coe_castRingHom, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at this
  rw [this]; split_ifs <;> simp

theorem conf_mhExists {C : Matrix ι ι ℤ} (h : IsConf 128 C) : MHExists 256 (2 * Fintype.card ι) := by
  have := mhExists_of_isMH (conf_to_mh h)
  simpa [Fintype.card_sum, two_mul] using this

lemma IsConf.submatrix {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {C : Matrix ι ι ℤ}
    (h : IsConf m C) (e : κ ≃ ι) : IsConf m (C.submatrix e e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [transpose_submatrix, h.symm]
  · intro i; exact h.diag _
  · intro i j hij; exact h.off _ _ (fun h' => hij (e.injective h'))
  · have hc : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
    have hm : modM m (C.submatrix e e) = (modM m C).submatrix e e := rfl
    rw [hm, transpose_submatrix, submatrix_mul_equiv _ _ _ e _, h.gram, hc]
    ext i j; by_cases hij : i = j <;> simp [one_apply, hij, e.injective.eq_iff]

lemma IsConf.signs {m : ℕ} {C : Matrix ι ι ℤ} (hC : IsConf m C) (d : ι → ℤ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) : IsConf m (diagonal d * C * diagonal d) := by
  have dd : ∀ i, d i * d i = 1 := fun i => by rcases hd i with h | h <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [transpose_mul, diagonal_transpose, hC.symm, Matrix.mul_assoc]
  · intro i; simp [mul_diagonal, diagonal_mul, hC.diag]
  · intro i j hij; simp only [mul_diagonal, diagonal_mul]
    rcases hd i with h | h <;> rcases hd j with h' | h' <;> rcases hC.off i j hij with h'' | h'' <;>
      simp [h, h', h'']
  · have sq : diagonal d * diagonal d = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact dd i
    rw [← modM_transpose, ← modM_mul]
    have : (diagonal d * C * diagonal d) * (diagonal d * C * diagonal d)ᵀ =
        diagonal d * (C * Cᵀ) * diagonal d := by
      simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal d) (diagonal d), sq, Matrix.one_mul]
    rw [this, modM_mul, modM_mul, modM_mul, modM_transpose, hC.gram, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, ← modM_mul, sq]
    ext i j; by_cases hij : i = j <;> simp [one_apply, hij]

end general

/-- Signed symmetric permutation and principal corner (index `Fin s`). -/
theorem conf_corner_select_fin {m s t : ℕ} (C : Matrix (Fin s) (Fin s) ℤ) (hC : IsConf m C)
    (hts : t ≤ s) (r : Fin t → Fin s) (hr : Function.Injective r)
    (d : Fin s → ℤ) (hd : ∀ i, d i = 1 ∨ d i = -1) (A : Matrix (Fin t) (Fin t) ℤ)
    (hA : ∀ k l, d (r k) * C (r k) (r l) * d (r l) = A k l) :
    ∃ B D, IsConf m (fromBlocks A B Bᵀ D : Matrix (Fin t ⊕ Fin (s - t)) (Fin t ⊕ Fin (s - t)) ℤ) := by
  let e := selEquiv r hr hts
  let H' := (diagonal d * C * diagonal d).submatrix e e
  have h2 : IsConf m H' := (hC.signs d hd).submatrix e
  refine ⟨H'.toBlocks₁₂, H'.toBlocks₂₂, ?_⟩
  have : fromBlocks A H'.toBlocks₁₂ H'.toBlocks₁₂ᵀ H'.toBlocks₂₂ = H' := by
    rw [← fromBlocks_toBlocks H']
    congr 1
    · ext k l
      simp [H', e, toBlocks₁₁, selEquiv_inl, mul_diagonal, diagonal_mul, hA]
    · ext k l
      have := congrFun (congrFun h2.symm (Sum.inr k)) (Sum.inl l)
      simp only [transpose_apply] at this
      simp [toBlocks₁₂, toBlocks₂₁, this]
  rw [this]; exact h2

theorem conf_corner_select {m s t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ)
    (hC : IsConf m C) (hcard : Fintype.card ι = s) (hts : t ≤ s) (r : Fin t → ι)
    (hr : Function.Injective r) (d : ι → ℤ) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (A : Matrix (Fin t) (Fin t) ℤ) (hA : ∀ k l, d (r k) * C (r k) (r l) * d (r l) = A k l) :
    ∃ B D, IsConf m (fromBlocks A B Bᵀ D : Matrix (Fin t ⊕ Fin (s - t)) (Fin t ⊕ Fin (s - t)) ℤ) := by
  subst hcard
  let e := Fintype.equivFin ι
  apply conf_corner_select_fin (C.submatrix e.symm e.symm) (hC.submatrix e.symm) hts (e ∘ r)
    (e.injective.comp hr) (d ∘ e.symm) (fun i => hd _) A
  intro k l; simpa using hA k l



/-! ## The inflation step -/

section inflate

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {τ ρ : Type*} [Fintype τ] [DecidableEq τ] [Fintype ρ] [DecidableEq ρ]

theorem conf_inflate (A : Matrix τ τ ℤ) (B : Matrix τ ρ ℤ) (D : Matrix ρ ρ ℤ)
    (hH : IsConf 128 (fromBlocks A B Bᵀ D)) (k : τ → τ → G → ℤ) (s : ℕ)
    (hsym : ∀ i j g, k j i g = k i j (-g)) (hdiag : ∀ i, k i i 0 = 0)
    (hoff : ∀ i j g, (i ≠ j ∨ g ≠ 0) → k i j g = 1 ∨ k i j g = -1)
    (hloc : ∀ i j u, ((∑ l, xcorr (k i l) (k j l) u : ℤ) : ZMod 128) =
      ((A * Aᵀ) i j : ZMod 128) - (if i = j then ((s : ZMod 128) - 1) else 0) +
        (if u = 0 ∧ i = j then ((s : ZMod 128) - 1) else 0))
    (L : τ → τ → ℤ) (hL : ∀ i j, ∑ z, k i j z - A i j = 64 * L i j)
    (hLrow : ∀ i, Even (∑ j, L i j))
    (ht : Even (Fintype.card τ)) (hp : (128 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hs : Fintype.card τ + Fintype.card ρ = s)
    (hcard : ((Fintype.card τ * Fintype.card G + Fintype.card ρ : ℕ) : ZMod 128) = (s : ZMod 128)) :
    IsConf 128 (inflate (cpatch k) B Bᵀ D) := by
  set R := rep ℤ τ G
  have hsymH := hH.symm
  rw [fromBlocks_transpose, transpose_transpose] at hsymH
  obtain ⟨hAs, -, -, hDs⟩ := Matrix.fromBlocks_inj.mp hsymH
  have hBpm : IsPM B := fun i r => hH.off (Sum.inl i) (Sum.inr r) (by simp)
  have hBTpm : IsPM Bᵀ := fun r i => hH.off (Sum.inr r) (Sum.inl i) (by simp)
  have hKs : (cpatch k)ᵀ = cpatch k := by
    ext ⟨i, x⟩ ⟨j, y⟩; simp only [transpose_apply, cpatch, of_apply]; rw [hsym, neg_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inflate, fromBlocks_transpose, hKs, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, hDs]
  · rintro (⟨i, x⟩ | r)
    · simp [inflate, cpatch, hdiag]
    · simpa [inflate] using hH.diag (Sum.inr r)
  · rintro (⟨i, x⟩ | r) (⟨j, y⟩ | r') hne
    · simp only [inflate, fromBlocks_apply₁₁, cpatch, of_apply]
      apply hoff
      by_cases hij : i = j
      · right; subst hij; intro h; apply hne; rw [sub_eq_zero.mp h]
      · left; exact hij
    · simp only [inflate, fromBlocks_apply₁₂]; rw [rep_mul_apply]; exact hBpm _ _
    · simp only [inflate, fromBlocks_apply₂₁]; rw [mul_repT_apply]; exact hBTpm _ _
    · simpa [inflate] using hH.off (Sum.inr r) (Sum.inr r') (by simpa using hne)
  · -- Gram: Lemma 4 over ZMod 128 with λ = s - 1
    have hg := hH.gram
    rw [modM_fromBlocks, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one,
      fromBlocks_smul, smul_zero, Fintype.card_sum, hs] at hg
    obtain ⟨h1, h2, -, h3⟩ := Matrix.fromBlocks_inj.mp hg
    have hsN : ((Fintype.card τ * Fintype.card G + Fintype.card ρ : ℕ) : ZMod 128) - 1 =
        (s : ZMod 128) - 1 := by rw [hcard]
    rw [modM_inflate, inflate_gram _ _ _ _ _ ((s : ZMod 128) - 1) h1 h2 h3]
    · rw [Fintype.card_sum, Fintype.card_prod, hsN]
    · rw [← modM_transpose, ← modM_mul, ← modM_transpose, ← modM_mul]
      refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
      rw [Matrix.add_apply, mul_repT_apply, rep_mul_apply]
      simp only [modM, map_apply, Int.coe_castRingHom, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
      rw [cpatch_gram_apply, hloc i j (x - y)]
      by_cases hij : i = j
      · subst hij
        by_cases hxy : x = y
        · subst hxy; simp
        · have : x - y ≠ 0 := sub_ne_zero.mpr hxy
          simp [hxy, this]
      · simp [hij]
    · have hX : modM 128 (cpatch k) * rep (ZMod 128) τ G - rep (ZMod 128) τ G * modM 128 A =
          modM 128 (cpatch k * rep ℤ τ G - rep ℤ τ G * A) := by
        rw [show modM 128 (cpatch k * rep ℤ τ G - rep ℤ τ G * A) =
            modM 128 (cpatch k * rep ℤ τ G) - modM 128 (rep ℤ τ G * A) from
          Matrix.map_sub _ (fun a b => map_sub _ a b) _ _, modM_mul, modM_mul, modM_rep]
      rw [hX]
      apply cross_zero _ (of fun (a : τ × G) j => L a.1 j) Bᵀ hBTpm 64 (by norm_num)
      · refine Matrix.ext fun ⟨i, x⟩ j => ?_
        rw [Matrix.sub_apply, cpatch_rep_apply, rep_mul_apply, hL]
        simp
      · rintro ⟨i, x⟩; exact hLrow i
    · exact ccT_zero Bᵀ hBTpm ht hp

end inflate

/-! ## Memoised local check for an arbitrary modulus `M` and `λ` -/

section check

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m t : ℕ}

def checkUM (M : ℕ) (ws : Fin m → G → ℤ) (c : Fin t → Fin t → ℤ) (σ : Fin t → Fin t → Fin m)
    (A : Matrix (Fin t) (Fin t) ℤ) (lam : ZMod M) (u : G) : Bool :=
  let tb := tabU ws u
  (List.finRange t).all fun i => (List.finRange t).all fun j =>
    decide ((((∑ l, c i l * c j l * tb.getD ((σ i l).val * m + (σ j l).val) 0 : ℤ)) : ZMod M) =
      ((A * Aᵀ) i j : ZMod M) - (if i = j then lam else 0) + (if u = 0 ∧ i = j then lam else 0))

theorem hloc_of_checkM (M : ℕ) (ws : Fin m → G → ℤ) (c : Fin t → Fin t → ℤ)
    (σ : Fin t → Fin t → Fin m) (A : Matrix (Fin t) (Fin t) ℤ) (lam : ZMod M)
    (h : ∀ u, checkUM M ws c σ A lam u = true) :
    ∀ i j u, ((∑ l, xcorr (dk ws c σ i l) (dk ws c σ j l) u : ℤ) : ZMod M) =
      ((A * Aᵀ) i j : ZMod M) - (if i = j then lam else 0) + (if u = 0 ∧ i = j then lam else 0) := by
  intro i j u
  have hu := h u
  simp only [checkUM, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hu
  rw [← hu i j]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tabU_get]
  have : dk ws c σ i l = fun z => c i l * ws (σ i l) z := rfl
  have h2 : dk ws c σ j l = fun z => c j l * ws (σ j l) z := rfl
  rw [this, h2, xcorr_smul]

end check

/-! ## Paley conference seed (kit layout) -/

section seed

variable (q : ℕ) [Fact q.Prime]

/-- Kit conference matrix on `Option (ZMod q)` (as `confE`). -/
def kitConf : Matrix (Option (ZMod q)) (Option (ZMod q)) ℤ := fun a b => confE q a b

theorem kitConf_isConf (h1 : q % 4 = 1) (m : ℕ) : IsConf m (kitConf q) := by
  have h2 : q ≠ 2 := by intro h; subst h; norm_num at h1
  have hcard : Fintype.card (ZMod q) % 4 = 1 := by rw [ZMod.card]; exact h1
  have hF : ringChar (ZMod q) ≠ 2 := ringChar_ne_two q h2
  have heq : kitConf q = Paley.conf (ZMod q) := by
    ext i j
    rcases i with _ | x <;> rcases j with _ | y <;> simp [kitConf, confE, Paley.conf, chiE_eq q h2]
  rw [heq]
  refine ⟨Paley.conf_symm hcard, ?_, ?_, ?_⟩
  · rintro (_ | x) <;> simp [Paley.conf, Paley.chi_zero]
  · rintro (_ | x) (_ | y) hne
    · exact absurd rfl hne
    · simp [Paley.conf]
    · simp [Paley.conf]
    · simp only [Paley.conf]
      exact Paley.chi_pm (sub_ne_zero.mpr (fun h => hne (by rw [h])))
  · rw [← modM_transpose, ← modM_mul, Paley.conf_gram hcard]
    ext i j
    simp only [modM, map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Int.coe_castRingHom, Fintype.card_option, ZMod.card]
    split_ifs <;> push_cast <;> ring

end seed

end Hadamard256
