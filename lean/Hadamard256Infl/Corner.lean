import Hadamard128.Basic

/-!
# Seed corners

* `corner_select`: if signed entries `α(r k) H (r k) (c l) β(c l)` of an `MH_m` matrix, over
  injective row/column choices `r c : Fin t → Fin s`, form the matrix `A`, then there is an
  `MH_m` matrix `fromBlocks A B C D` indexed by `Fin t ⊕ Fin (s - t)`.
* `exact_corner4` / `exact_corner2`: every exact Hadamard matrix of order `s ≥ 4` (resp. `≥ 2`)
  has a signed corner equal to the GS array of ones `cornerA4` (resp. `A2`).  The `cornerA4` case is the
  triple-pattern counting argument: with `u_k(j) = ±H k j H 0 j`, orthogonality gives
  `∑_j ∏_k (1 + e_k u_k j) = s + e₁e₂e₃ T`, so all four patterns with `e₁e₂e₃ = sign T` occur.
-/

open Matrix

namespace Hadamard256

open Hadamard128

/-- GS array of four `1 × 1` ones (sign convention of the GS array). -/
def cornerA4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, -1, -1; 1, 1, -1, 1; 1, 1, 1, -1; 1, -1, 1, 1]

/-- The two-word array `[a, -bR; bR, a]` of `1 × 1` ones. -/
def A2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 1, 1]

section select

variable {m s t : ℕ}

/-- `Fin t ⊕ Fin (s - t) ≃ Fin s` sending `inl k` to `r k`. -/
noncomputable def selEquiv (r : Fin t → Fin s) (hr : Function.Injective r) (hts : t ≤ s) :
    Fin t ⊕ Fin (s - t) ≃ Fin s :=
  let e1 : Fin t ≃ {a // a ∈ Set.range r} := Equiv.ofInjective r hr
  have hc : Fintype.card {a // ¬ a ∈ Set.range r} = s - t := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    rw [Set.card_range_of_injective hr, Fintype.card_fin]
  let e2 : Fin (s - t) ≃ {a // ¬ a ∈ Set.range r} := (Fintype.equivFinOfCardEq hc).symm
  (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun a => a ∈ Set.range r))

lemma selEquiv_inl (r : Fin t → Fin s) (hr : Function.Injective r) (hts : t ≤ s) (k : Fin t) :
    selEquiv r hr hts (Sum.inl k) = r k := by
  simp [selEquiv, Equiv.ofInjective]

theorem corner_select (H : Matrix (Fin s) (Fin s) ℤ) (hH : IsMH m H) (hts : t ≤ s)
    (r c : Fin t → Fin s) (hr : Function.Injective r) (hc : Function.Injective c)
    (α β : Fin s → ℤ) (hα : ∀ i, α i = 1 ∨ α i = -1) (hβ : ∀ i, β i = 1 ∨ β i = -1)
    (A : Matrix (Fin t) (Fin t) ℤ) (hA : ∀ k l, α (r k) * H (r k) (c l) * β (c l) = A k l) :
    ∃ B C D, IsMH m (fromBlocks A B C D : Matrix (Fin t ⊕ Fin (s - t)) (Fin t ⊕ Fin (s - t)) ℤ) := by
  have h1 := (hH.signs α β hα hβ).submatrix (selEquiv r hr hts) (selEquiv c hc hts)
  set H' := (diagonal α * H * diagonal β).submatrix (selEquiv r hr hts) (selEquiv c hc hts)
  refine ⟨H'.toBlocks₁₂, H'.toBlocks₂₁, H'.toBlocks₂₂, ?_⟩
  have : fromBlocks A H'.toBlocks₁₂ H'.toBlocks₂₁ H'.toBlocks₂₂ = H' := by
    rw [← fromBlocks_toBlocks H']
    congr 1
    ext k l
    simp [H', toBlocks₁₁, selEquiv_inl, mul_diagonal, diagonal_mul, hA]
  rw [this]; exact h1

end select

section exact

variable {s : ℕ}

/-- `∑_j ∏_k (1 + e_k u_k j)` for three `±1` functions with zero sums and zero pairwise products. -/
lemma pattern_sum (u1 u2 u3 : Fin s → ℤ) (e1 e2 e3 : ℤ)
    (s1 : ∑ j, u1 j = 0) (s2 : ∑ j, u2 j = 0) (s3 : ∑ j, u3 j = 0)
    (s12 : ∑ j, u1 j * u2 j = 0) (s13 : ∑ j, u1 j * u3 j = 0) (s23 : ∑ j, u2 j * u3 j = 0) :
    ∑ j, (1 + e1 * u1 j) * (1 + e2 * u2 j) * (1 + e3 * u3 j)
      = s + e1 * e2 * e3 * ∑ j, u1 j * u2 j * u3 j := by
  have : ∀ j, (1 + e1 * u1 j) * (1 + e2 * u2 j) * (1 + e3 * u3 j)
      = 1 + e1 * u1 j + e2 * u2 j + e3 * u3 j + e1 * e2 * (u1 j * u2 j) + e1 * e3 * (u1 j * u3 j)
        + e2 * e3 * (u2 j * u3 j) + e1 * e2 * e3 * (u1 j * u2 j * u3 j) := fun j => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2, s3, s12, s13, s23]
  simp

lemma pm_factor (u : ℤ) (hu : u = 1 ∨ u = -1) (e : ℤ) (he : e = 1 ∨ e = -1) :
    (1 + e * u = 0 ∨ 1 + e * u = 2) ∧ (1 + e * u = 2 ↔ u = e) := by
  rcases hu with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num

/-- If the pattern sum is positive, the pattern occurs. -/
lemma pattern_exists (u1 u2 u3 : Fin s → ℤ) (h1 : ∀ j, u1 j = 1 ∨ u1 j = -1)
    (h2 : ∀ j, u2 j = 1 ∨ u2 j = -1) (h3 : ∀ j, u3 j = 1 ∨ u3 j = -1) (e1 e2 e3 : ℤ)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1)
    (hpos : 0 < ∑ j, (1 + e1 * u1 j) * (1 + e2 * u2 j) * (1 + e3 * u3 j)) :
    ∃ j, u1 j = e1 ∧ u2 j = e2 ∧ u3 j = e3 := by
  by_contra hno
  push_neg at hno
  have : ∀ j, (1 + e1 * u1 j) * (1 + e2 * u2 j) * (1 + e3 * u3 j) = 0 := by
    intro j
    obtain ⟨a1, b1⟩ := pm_factor _ (h1 j) _ he1
    obtain ⟨a2, b2⟩ := pm_factor _ (h2 j) _ he2
    obtain ⟨a3, b3⟩ := pm_factor _ (h3 j) _ he3
    rcases a1 with z1 | t1
    · simp [z1]
    rcases a2 with z2 | t2
    · simp [z2]
    rcases a3 with z3 | t3
    · simp [z3]
    exact absurd (b3.mp t3) (hno j (b1.mp t1) (b2.mp t2))
  simp [this] at hpos

variable (H : Matrix (Fin s) (Fin s) ℤ) (hpm : IsPM H) (hex : H * Hᵀ = (s : ℤ) • 1)
include hpm hex

lemma row_orth (i k : Fin s) (hik : i ≠ k) : ∑ j, H i j * H k j = 0 := by
  have := congrFun (congrFun hex i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, hik] using this

lemma sq_one (i j : Fin s) : H i j * H i j = 1 := by rcases hpm i j with h | h <;> simp [h]

theorem exact_corner4 (hs : 4 ≤ s) :
    ∃ B C D, IsMH 256 (fromBlocks cornerA4 B C D : Matrix (Fin 4 ⊕ Fin (s - 4)) (Fin 4 ⊕ Fin (s - 4)) ℤ) := by
  have hMH : IsMH 256 H := IsMH.of_exact 256 hpm (by rw [Fintype.card_fin]; exact hex)
  let r0 : Fin s := ⟨0, by omega⟩
  let r1 : Fin s := ⟨1, by omega⟩
  let r2 : Fin s := ⟨2, by omega⟩
  let r3 : Fin s := ⟨3, by omega⟩
  let v : Fin s → Fin s → ℤ := fun k j => H k j * H r0 j
  have vpm : ∀ k j, v k j = 1 ∨ v k j = -1 := by
    intro k j; rcases hpm k j with h | h <;> rcases hpm r0 j with h' | h' <;> simp [v, h, h']
  have vsum : ∀ k, k ≠ r0 → ∑ j, v k j = 0 := fun k hk => row_orth H hpm hex k r0 hk
  have vprod : ∀ k l, k ≠ l → ∑ j, v k j * v l j = 0 := by
    intro k l hkl
    have : ∀ j, v k j * v l j = H k j * H l j := by
      intro j; simp only [v]
      calc H k j * H r0 j * (H l j * H r0 j) = H k j * H l j * (H r0 j * H r0 j) := by ring
        _ = H k j * H l j := by rw [sq_one H hpm hex, mul_one]
    simp only [this]; exact row_orth H hpm hex k l hkl
  set T := ∑ j, v r1 j * v r2 j * v r3 j
  -- flip row 1 if T < 0
  obtain ⟨ε, hε, hεT⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * T := by
    by_cases hT : 0 ≤ T
    · exact ⟨1, Or.inl rfl, by simpa using hT⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  let u1 : Fin s → ℤ := fun j => ε * v r1 j
  have u1pm : ∀ j, u1 j = 1 ∨ u1 j = -1 := by
    intro j; rcases hε with h | h <;> rcases vpm r1 j with h' | h' <;> simp [u1, h, h']
  have n01 : r1 ≠ r0 := by simp [r1, r0, Fin.ext_iff]
  have n02 : r2 ≠ r0 := by simp [r2, r0, Fin.ext_iff]
  have n03 : r3 ≠ r0 := by simp [r3, r0, Fin.ext_iff]
  have n12 : r1 ≠ r2 := by simp [r1, r2, Fin.ext_iff]
  have n13 : r1 ≠ r3 := by simp [r1, r3, Fin.ext_iff]
  have n23 : r2 ≠ r3 := by simp [r2, r3, Fin.ext_iff]
  have s1 : ∑ j, u1 j = 0 := by simp only [u1, ← Finset.mul_sum, vsum r1 n01, mul_zero]
  have s12 : ∑ j, u1 j * v r2 j = 0 := by
    simp only [u1, mul_assoc, ← Finset.mul_sum, vprod r1 r2 n12, mul_zero]
  have s13 : ∑ j, u1 j * v r3 j = 0 := by
    simp only [u1, mul_assoc, ← Finset.mul_sum, vprod r1 r3 n13, mul_zero]
  have hT' : ∑ j, u1 j * v r2 j * v r3 j = ε * T := by
    simp only [u1, T, Finset.mul_sum]; congr 1; ext j; ring
  have find : ∀ e1 e2 e3 : ℤ, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) →
      e1 * e2 * e3 = 1 → ∃ j, u1 j = e1 ∧ v r2 j = e2 ∧ v r3 j = e3 := by
    intro e1 e2 e3 h1 h2 h3 hprod
    apply pattern_exists u1 (v r2) (v r3) u1pm (vpm r2) (vpm r3) e1 e2 e3 h1 h2 h3
    rw [pattern_sum u1 (v r2) (v r3) e1 e2 e3 s1 (vsum r2 n02) (vsum r3 n03) s12 s13
      (vprod r2 r3 n23), hprod, hT', one_mul]
    have : (0 : ℤ) < s := by exact_mod_cast (show 0 < s by omega)
    linarith
  obtain ⟨j0, a0, b0, c0⟩ := find 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by norm_num)
  obtain ⟨j1, a1, b1, c1⟩ := find (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  obtain ⟨j2, a2, b2, c2⟩ := find 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (by norm_num)
  obtain ⟨j3, a3, b3, c3⟩ := find (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by norm_num)
  let r : Fin 4 → Fin s := ![r0, r1, r2, r3]
  let c : Fin 4 → Fin s := ![j0, j1, j2, j3]
  have hr : Function.Injective r := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [r, r0, r1, r2, r3, Fin.ext_iff]
  have hc : Function.Injective c := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [c] <;> (try norm_num at *)
  -- row signs: ε on row 1; column signs: H r0 j times the target first-row sign
  let α : Fin s → ℤ := fun i => if i = r1 then ε else 1
  let tsign : Fin s → ℤ := fun j => if j = j0 then 1 else -1
  let β : Fin s → ℤ := fun j => H r0 j * tsign j
  have hα : ∀ i, α i = 1 ∨ α i = -1 := by intro i; simp only [α]; split_ifs <;> simp [hε]
  have hβ : ∀ i, β i = 1 ∨ β i = -1 := by
    intro i; simp only [β, tsign]; split_ifs <;> rcases hpm r0 i with h | h <;> simp [h]
  have key : ∀ k j, α (r k) * H (r k) j * β j =
      (if k = 0 then 1 else if k = 1 then u1 j else if k = 2 then v r2 j else v r3 j) * tsign j := by
    intro k j
    fin_cases k
    · simp [α, β, r, r0, r1, Fin.ext_iff]; rw [← mul_assoc, sq_one H hpm hex, one_mul]
    · simp [α, β, r, u1, v]; ring
    · simp [α, β, r, v, r1, r2, Fin.ext_iff]; ring
    · simp [α, β, r, v, r1, r3, Fin.ext_iff]; ring
  have j0ne : ∀ j, j = j1 ∨ j = j2 ∨ j = j3 → j ≠ j0 := by
    rintro j (rfl | rfl | rfl) h
    · rw [h] at a1; rw [a1] at a0; norm_num at a0
    · rw [h] at b2; rw [b2] at b0; norm_num at b0
    · rw [h] at a3; rw [a3] at a0; norm_num at a0
  have t1 := j0ne j1 (Or.inl rfl)
  have t2 := j0ne j2 (Or.inr (Or.inl rfl))
  have t3 := j0ne j3 (Or.inr (Or.inr rfl))
  apply corner_select H hMH hs r c hr hc α β hα hβ
  intro k l
  rw [key]
  fin_cases k <;> fin_cases l <;> simp [c, tsign, cornerA4, t1, t2, t3, a0, b0, c0, a1, b1, c1, a2, b2, c2,
    a3, b3, c3]

theorem exact_corner2 (hs : 2 ≤ s) :
    ∃ B C D, IsMH 256 (fromBlocks A2 B C D : Matrix (Fin 2 ⊕ Fin (s - 2)) (Fin 2 ⊕ Fin (s - 2)) ℤ) := by
  have hMH : IsMH 256 H := IsMH.of_exact 256 hpm (by rw [Fintype.card_fin]; exact hex)
  let r0 : Fin s := ⟨0, by omega⟩
  let r1 : Fin s := ⟨1, by omega⟩
  let v : Fin s → ℤ := fun j => H r1 j * H r0 j
  have vpm : ∀ j, v j = 1 ∨ v j = -1 := by
    intro j; rcases hpm r1 j with h | h <;> rcases hpm r0 j with h' | h' <;> simp [v, h, h']
  have n01 : r1 ≠ r0 := by simp [r1, r0, Fin.ext_iff]
  have vs : ∑ j, v j = 0 := row_orth H hpm hex r1 r0 n01
  have find : ∀ e : ℤ, (e = 1 ∨ e = -1) → ∃ j, v j = e := by
    intro e he
    by_contra hno; push_neg at hno
    have : ∀ j, 1 + e * v j = 0 := by
      intro j; rcases he with rfl | rfl <;> rcases vpm j with h | h
      · exact absurd h (hno j)
      · simp [h]
      · simp [h]
      · exact absurd h (hno j)
    have hsum : ∑ j, (1 + e * v j) = s := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, vs]
    simp [this] at hsum; omega
  obtain ⟨j0, h0⟩ := find 1 (Or.inl rfl)
  obtain ⟨j1, h1⟩ := find (-1) (Or.inr rfl)
  have hne : j1 ≠ j0 := by intro h; rw [h, h0] at h1; norm_num at h1
  let r : Fin 2 → Fin s := ![r0, r1]
  let c : Fin 2 → Fin s := ![j0, j1]
  have hr : Function.Injective r := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [r, r0, r1, Fin.ext_iff]
  have hc : Function.Injective c := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [c]
  let tsign : Fin s → ℤ := fun j => if j = j0 then 1 else -1
  let β : Fin s → ℤ := fun j => H r0 j * tsign j
  have hβ : ∀ i, β i = 1 ∨ β i = -1 := by
    intro i; simp only [β, tsign]; split_ifs <;> rcases hpm r0 i with h | h <;> simp [h]
  apply corner_select H hMH hs r c hr hc (fun _ => 1) β (fun _ => Or.inl rfl) hβ
  intro k l
  fin_cases k <;> fin_cases l
  · simp [r, c, β, tsign, A2, sq_one H hpm hex]
  · simp [r, c, β, tsign, A2, hne, sq_one H hpm hex]
  · simp [r, c, β, tsign, A2]
    have := h0; simp only [v] at this; rw [← this]
  · simp [r, c, β, tsign, A2, hne]
    have := h1; simp only [v] at this; linarith [this]

end exact

end Hadamard256
