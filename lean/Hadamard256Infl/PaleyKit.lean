import Paley.Construction
import Hadamard256Infl.Corner
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Concrete Paley seeds in the kit's layout

* `chiE q` : Euler-criterion quadratic character on `ZMod q` (computable), `chiE_eq` : it equals
  `quadraticChar (ZMod q)` for an odd prime `q`.
* `kitI q` : the kit's Paley I matrix (`[[1, 1ᵀ], [-1, I + Q]]`, `Q x y = χ (y - x)`) on
  `Option (ZMod q)`; `kitI_eq` shows `kitI q = D (paleyI)ᵀ D` with L2's `paleyI`, so it is exact
  (`exact_transpose`) and `MH_m` for every `m` (`kitI_isMH`).
* `kitII q` : the kit's Paley II matrix `[[C+I, C-I], [C-I, -C-I]]` on `Option (ZMod q) × Fin 2`;
  `kitII_isMH` from L2's `paleyII_gram` by sign changes.
* `corner_select_gen` : `corner_select` for an arbitrary finite index type.
-/

open Matrix

namespace Hadamard256

open Hadamard128

/-- Euler's criterion on `ZMod q`. -/
def chiE (q : ℕ) (a : ZMod q) : ℤ := if a = 0 then 0 else if a ^ (q / 2) = 1 then 1 else -1

section prime

variable (q : ℕ) [hq : Fact q.Prime]

lemma ringChar_ne_two (h2 : q ≠ 2) : ringChar (ZMod q) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact h2

lemma chiE_eq (h2 : q ≠ 2) (a : ZMod q) : chiE q a = Paley.χ (ZMod q) a := by
  unfold chiE Paley.χ
  by_cases ha : a = 0
  · subst ha; simp
  · rw [if_neg ha, quadraticChar_eq_pow_of_char_ne_two (ringChar_ne_two q h2) ha, ZMod.card]

/-- Exact Hadamard: `H Hᵀ = n I` implies `Hᵀ H = n I` (over ℚ, `mul_eq_one_comm`). -/
lemma exact_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) (n : ℕ)
    (hn : n ≠ 0) (h : H * Hᵀ = (n : ℤ) • 1) : Hᵀ * H = (n : ℤ) • 1 := by
  let f := Int.castRingHom ℚ
  have hq : H.map f * ((1 / (n : ℚ)) • (H.map f)ᵀ) = 1 := by
    rw [Matrix.mul_smul, ← transpose_map, ← Matrix.map_mul, h]
    ext i j
    simp only [Matrix.smul_apply, map_apply, Matrix.one_apply, smul_eq_mul, f]
    split_ifs <;> simp [hn]
  have hq' := mul_eq_one_comm.mp hq
  rw [Matrix.smul_mul] at hq'
  have hm : (Hᵀ * H).map f = (((n : ℤ) • (1 : Matrix ι ι ℤ))).map f := by
    rw [Matrix.map_mul, transpose_map]
    have : (H.map f)ᵀ * H.map f = (n : ℚ) • 1 := by
      have h2 := congrArg (fun M => (n : ℚ) • M) hq'
      simp only [smul_smul] at h2
      rw [show (n : ℚ) * (1 / n) = 1 by field_simp, one_smul] at h2
      exact h2
    rw [this]; ext i j
    simp only [Matrix.smul_apply, map_apply, Matrix.one_apply, smul_eq_mul, f]
    split_ifs <;> simp
  exact Matrix.map_injective (Int.cast_injective) hm

/-- Kit Paley I layout on `Option (ZMod q)`. -/
def kitI : Matrix (Option (ZMod q)) (Option (ZMod q)) ℤ
  | none, _ => 1
  | some _, none => -1
  | some x, some y => if x = y then 1 else chiE q (y - x)

def dI : Option (ZMod q) → ℤ
  | none => -1
  | some _ => 1

lemma kitI_eq (h2 : q ≠ 2) : kitI q = diagonal (dI q) * (Paley.paleyI (ZMod q))ᵀ * diagonal (dI q) := by
  ext i j
  simp only [mul_diagonal, diagonal_mul, transpose_apply]
  rcases i with _ | x <;> rcases j with _ | y <;> simp [kitI, dI, Paley.paleyI, Paley.e, chiE_eq q h2]
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

theorem kitI_isMH (h3 : q % 4 = 3) (m : ℕ) : IsMH m (kitI q) := by
  have h2 : q ≠ 2 := by intro h; subst h; norm_num at h3
  have hcard : Fintype.card (ZMod q) % 4 = 3 := by rw [ZMod.card]; exact h3
  have hex := Paley.paleyI_gram (F := ZMod q) hcard
  have ht := exact_transpose _ _ (by simp) hex
  have hT : IsMH m (Paley.paleyI (ZMod q))ᵀ :=
    IsMH.of_exact m (fun i j => Paley.paleyI_pm j i) (by rw [transpose_transpose]; exact ht)
  rw [kitI_eq q h2]
  exact hT.signs _ _ (fun i => by rcases i <;> simp [dI]) (fun i => by rcases i <;> simp [dI])

/-- Kit Paley II layout: `[[C+I, C-I], [C-I, -C-I]]`, index `(x, block)`. -/
def confE : Option (ZMod q) → Option (ZMod q) → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some x, some y => chiE q (x - y)

def kitII : Matrix (Option (ZMod q) × Fin 2) (Option (ZMod q) × Fin 2) ℤ :=
  fun a b =>
    let c := confE q a.1 b.1
    let d : ℤ := if a.1 = b.1 then 1 else 0
    if a.2 = 0 then (if b.2 = 0 then c + d else c - d) else (if b.2 = 0 then c - d else -c - d)

def sII (a : Option (ZMod q) × Fin 2) : ℤ := if a.2 = 0 then 1 else -1

lemma kitII_eq (h2 : q ≠ 2) :
    kitII q = diagonal (sII q) * Paley.paleyII (ZMod q) * diagonal (sII q) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [mul_diagonal, diagonal_mul, Paley.paleyII, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, kitII, sII]
  have hc : confE q i j = Paley.conf (ZMod q) i j := by
    rcases i with _ | x <;> rcases j with _ | y <;> simp [confE, Paley.conf, chiE_eq q h2]
  rw [hc]
  fin_cases a <;> fin_cases b <;> simp [Paley.A2, Paley.B2] <;> split_ifs <;> ring

theorem kitII_isMH (h1 : q % 4 = 1) (m : ℕ) : IsMH m (kitII q) := by
  have h2 : q ≠ 2 := by intro h; subst h; norm_num at h1
  have hcard : Fintype.card (ZMod q) % 4 = 1 := by rw [ZMod.card]; exact h1
  have hP : IsMH m (Paley.paleyII (ZMod q)) :=
    IsMH.of_exact m Paley.paleyII_pm (Paley.paleyII_gram hcard)
  rw [kitII_eq q h2]
  exact hP.signs _ _ (fun i => by unfold sII; split_ifs <;> simp)
    (fun i => by unfold sII; split_ifs <;> simp)

end prime

/-- Kit row index → `Option (ZMod q)` (Paley I layout). -/
def kidxI (q : ℕ) (i : ℕ) : Option (ZMod q) := if i = 0 then none else some ((i - 1 : ℕ) : ZMod q)

/-- Kit row index → `Option (ZMod q) × Fin 2` (Paley II block layout, blocks of size `q + 1`). -/
def kidxII (q : ℕ) (i : ℕ) : Option (ZMod q) × Fin 2 :=
  (kidxI q (i % (q + 1)), if i / (q + 1) = 0 then 0 else 1)

/-- `corner_select` on an arbitrary finite index type of cardinality `s`. -/
theorem corner_select_gen {m s t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) (hH : IsMH m H) (hcard : Fintype.card ι = s) (hts : t ≤ s)
    (r c : Fin t → ι) (hr : Function.Injective r) (hc : Function.Injective c)
    (α β : ι → ℤ) (hα : ∀ i, α i = 1 ∨ α i = -1) (hβ : ∀ i, β i = 1 ∨ β i = -1)
    (A : Matrix (Fin t) (Fin t) ℤ) (hA : ∀ k l, α (r k) * H (r k) (c l) * β (c l) = A k l) :
    ∃ B C D, IsMH m (fromBlocks A B C D : Matrix (Fin t ⊕ Fin (s - t)) (Fin t ⊕ Fin (s - t)) ℤ) := by
  subst hcard
  let e := Fintype.equivFin ι
  have h1 : IsMH m (Matrix.reindex e e H) := hH.reindex e
  apply corner_select (Matrix.reindex e e H) h1 hts (e ∘ r) (e ∘ c)
    (e.injective.comp hr) (e.injective.comp hc) (α ∘ e.symm) (β ∘ e.symm)
    (fun i => hα _) (fun i => hβ _) A
  intro k l
  simpa [Matrix.reindex_apply] using hA k l

end Hadamard256
