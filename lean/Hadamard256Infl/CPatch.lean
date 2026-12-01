import Hadamard256Infl.Circ
import Hadamard256Infl.Inflation

/-!
# Group-circulant patches (LEAN_PROOF_SPEC §D, "group-circulant patches")

A patch with `t × t` blocks that are group-developed over a finite abelian group `G`:
`K((i,x),(j,y)) = k i j (x - y)`.  Then
* `(K Kᵀ)((i,x),(j,y)) = ∑_l xcorr (k i l) (k j l) (x - y)` — only `t² |G|` local values;
* `(K R)((i,x), j) = ∑_z k i j z` (block row sums).

`cpatch_step` is Lemma 4 at modulus 256 for such a patch: the local shift conditions at every
`u : G` (including `u = 0`), the constant-direction parity condition `∑ k i j - A i j = 128 L i j`
with even row sums of `L`, `t` even and `|G| ≡ 1 (mod 128)` give `MH_256(s + t(|G| - 1))` from a
seed with corner `A`.  Every hypothesis is a finite check on compact data.
-/

open Matrix

namespace Hadamard256

open Hadamard128

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- `K((i,x),(j,y)) = k i j (x - y)`. -/
def cpatch (k : τ → τ → G → ℤ) : Matrix (τ × G) (τ × G) ℤ := of fun a b => k a.1 b.1 (a.2 - b.2)

lemma cpatch_gram_apply (k : τ → τ → G → ℤ) (i j : τ) (x y : G) :
    (cpatch k * (cpatch k)ᵀ) (i, x) (j, y) = ∑ l, xcorr (k i l) (k j l) (x - y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cpatch, of_apply, transpose_apply, xcorr]
  exact Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun z => by
    simp only [Equiv.subLeft_apply]; congr 2 <;> abel_nf)

lemma cpatch_rep_apply (k : τ → τ → G → ℤ) (i j : τ) (x : G) :
    (cpatch k * rep ℤ τ G) (i, x) j = ∑ z, k i j z := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [cpatch, of_apply, rep, if_true, mul_one]
    exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
  · intro b _ hb; simp [rep, hb]
  · simp

/-- Lemma 4 at modulus 256 for a group-circulant patch. -/
theorem cpatch_step {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (A : Matrix τ τ ℤ) (k : τ → τ → G → ℤ) (s : ℕ)
    (hk : ∀ i j z, k i j z = 1 ∨ k i j z = -1)
    (hloc : ∀ i j u, ((∑ l, xcorr (k i l) (k j l) u : ℤ) : ZMod 256) =
      ((A * Aᵀ) i j : ZMod 256) - (if i = j then (s : ZMod 256) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 256) else 0))
    (L : τ → τ → ℤ) (hL : ∀ i j, ∑ z, k i j z - A i j = 128 * L i j)
    (hLrow : ∀ i, Even (∑ j, L i j))
    (ht : Even (Fintype.card τ)) (hp : (256 : ℤ) ∣ 2 * ((Fintype.card G : ℤ) - 1))
    (hs : Fintype.card τ + Fintype.card ρ = s)
    (hcard : ((Fintype.card τ * Fintype.card G + Fintype.card ρ : ℕ) : ZMod 256) = (s : ZMod 256))
    (hseed : ∃ B C D, IsMH 256 (fromBlocks A B C D : Matrix (τ ⊕ ρ) (τ ⊕ ρ) ℤ)) :
    MHExists 256 (Fintype.card τ * Fintype.card G + Fintype.card ρ) := by
  obtain ⟨B, C, D, hH⟩ := hseed
  have hsN : ((Fintype.card τ + Fintype.card ρ : ℕ) : ZMod 256) = (s : ZMod 256) := by rw [hs]
  have hmain : IsMH 256 (inflate (cpatch k) B C D) := by
    apply isMH_inflate A B C D (cpatch k) hH (fun a b => hk _ _ _)
    · rw [hsN, ← modM_transpose, ← modM_mul, ← modM_transpose, ← modM_mul]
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
    · -- K R - R A = 128 L', rows of L' have even sums
      have hX : modM 256 (cpatch k) * rep (ZMod 256) τ G - rep (ZMod 256) τ G * modM 256 A =
          modM 256 (cpatch k * rep ℤ τ G - rep ℤ τ G * A) := by
        rw [show modM 256 (cpatch k * rep ℤ τ G - rep ℤ τ G * A) =
            modM 256 (cpatch k * rep ℤ τ G) - modM 256 (rep ℤ τ G * A) from
          Matrix.map_sub _ (fun a b => map_sub _ a b) _ _, modM_mul, modM_mul, modM_rep]
      rw [hX]
      apply cross_zero _ (of fun (a : τ × G) j => L a.1 j) C
        (fun i j => hH.pm (Sum.inr i) (Sum.inl j)) 128 (by norm_num)
      · refine Matrix.ext fun ⟨i, x⟩ j => ?_
        rw [Matrix.sub_apply, cpatch_rep_apply, rep_mul_apply, hL]
        simp
      · rintro ⟨i, x⟩; exact hLrow i
    · exact ccT_zero C (fun i j => hH.pm (Sum.inr i) (Sum.inl j)) ht hp
    · rw [hcard, hsN]
  have := mhExists_of_isMH hmain
  simpa [Fintype.card_sum, Fintype.card_prod] using this

end Hadamard256
