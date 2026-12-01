import Miyamoto.Field
import Paley.PrimePower
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Miyamoto I: `H(q - 1)` and `q ≡ 1 (mod 4)` a prime power give `H(4q)`

* `transpose_mul_self_of` : a square integer matrix with `H Hᵀ = n I` (`n ≠ 0`) has `Hᵀ H = n I`.
* `miyamoto_hadamard` : finite field `F`, `|F| ≡ 1 (mod 4)`, `HadamardExists (|F| - 1)` ⇒
  `HadamardExists (4 |F|)`.
* `miyamoto_pp` : the same for `q = p ^ k` via `GaloisField p k`.
-/

open Matrix Finset

namespace Miyamoto

open Hadamard128 (IsPM)

lemma transpose_mul_self_of {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) (n : ℕ)
    (hn : n ≠ 0) (h : H * Hᵀ = (n : ℤ) • 1) : Hᵀ * H = (n : ℤ) • 1 := by
  let f := Int.castRingHom ℚ
  have h1 : H.map f * ((n : ℚ)⁻¹ • (H.map f)ᵀ) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.transpose_map, ← Matrix.map_mul, h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, f]
    split_ifs
    · simp only [mul_one, eq_intCast, Int.cast_natCast]
      field_simp
    · simp
  have h2 := mul_eq_one_comm.mp h1
  apply Matrix.map_injective (f := f) (RingHom.injective_int f)
  show (Hᵀ * H).map f = ((n : ℤ) • (1 : Matrix ι ι ℤ)).map f
  rw [Matrix.map_mul, Matrix.transpose_map]
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h3 : (H.map f)ᵀ * H.map f = (n : ℚ) • 1 := by
    have := congrArg (fun A => (n : ℚ) • A) h2
    simp only [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn', one_smul] at this
    exact this
  rw [h3]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, f]
  split_ifs <;> simp

section kblocks

variable {m : ℕ} (K : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℤ)

def Kb (u v : Fin 2) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun x y => K (u, x) (v, y)

lemma blk (u w : Fin 2) (x z : Fin m) :
    (Kb K u 0 * (Kb K w 0)ᵀ + Kb K u 1 * (Kb K w 1)ᵀ) x z = (K * Kᵀ) (u, x) (w, z) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Kb, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

lemma blkT (v v' : Fin 2) (y y' : Fin m) :
    ((Kb K 0 v)ᵀ * Kb K 0 v' + (Kb K 1 v)ᵀ * Kb K 1 v') y y' = (Kᵀ * K) (v, y) (v', y') := by
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Kb, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

end kblocks

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem miyamoto_hadamard (hq : Fintype.card F % 4 = 1)
    (hH : Paley.HadamardExists (Fintype.card F - 1)) :
    Paley.HadamardExists (4 * Fintype.card F) := by
  obtain ⟨hceq, hcsum⟩ := card_sq_nsq (hF_of hq)
  set m := Fintype.card (Sq F) with hmdef
  have h2 : 1 < Fintype.card F := Fintype.one_lt_card
  have hm : 2 * m + 1 = Fintype.card F := by omega
  have hq1 : Fintype.card F - 1 = 2 * m := by omega
  have hn : 2 * m ≠ 0 := by omega
  let σ : Fin m ≃ Sq F := (Fintype.equivFin (Sq F)).symm
  let τ : Fin m ≃ NSq F := (Fintype.equivFinOfCardEq hceq.symm).symm
  obtain ⟨H, hpm, hHH⟩ := hH
  let e : Fin 2 × Fin m ≃ Fin (Fintype.card F - 1) := finProdFinEquiv.trans (finCongr hq1.symm)
  let K : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℤ := H.submatrix e e
  have hKK : K * Kᵀ = ((2 * m : ℕ) : ℤ) • 1 := by
    show H.submatrix e e * (H.submatrix e e)ᵀ = _
    rw [transpose_submatrix, submatrix_mul_equiv _ _ _ e _, hHH]
    ext i j
    simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff,
      smul_eq_mul, hq1]
  have hKt := transpose_mul_self_of K (2 * m) hn hKK
  have hKpm : ∀ i j, K i j = 1 ∨ K i j = -1 := fun i j => hpm _ _
  have entry : ∀ (A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℤ),
      A = ((2 * m : ℕ) : ℤ) • 1 → ∀ u w x z, A (u, x) (w, z) =
        if u = w ∧ x = z then ((2 * m : ℕ) : ℤ) else 0 := by
    intro A hA u w x z; rw [hA]; simp [Matrix.one_apply, Prod.mk.injEq]
  let K1 := Kb K 0 0
  let K2 := Kb K 0 1
  let K3 := -(Kb K 1 0)
  let K4 := Kb K 1 1
  have hyp : Hyp (C1 σ) (C2 σ τ) (C4 τ) K1 K2 K3 K4 := by
    refine
      { hC11 := hC11 hq hm, hC22 := hC22 hq hm, hC12 := hC12 hq,
        hK11 := ?_, hK22 := ?_, hK12 := ?_, hKt11 := ?_, hKt22 := ?_, hKt12 := ?_,
        r1 := r1_C1 hq, r4 := r4_C4 hq, r2 := r2_C2 hq, r2t := r2t_C2 hq,
        d1 := ?_, d4 := ?_, p1 := ?_, p4 := ?_, p2 := ?_,
        k1 := fun x y => hKpm _ _, k2 := fun x y => hKpm _ _, k3 := ?_, k4 := fun x y => hKpm _ _ }
    · ext x z
      have := blk K 0 0 x z
      simp only [K1, K2] at this ⊢
      rw [this, entry _ hKK]; simp [Matrix.one_apply]
    · ext x z
      have := blk K 1 1 x z
      simp only [K3, K4, transpose_neg, neg_mul_neg] at this ⊢
      rw [this, entry _ hKK]; simp [Matrix.one_apply]
    · have h01 : Kb K 0 0 * (Kb K 1 0)ᵀ + Kb K 0 1 * (Kb K 1 1)ᵀ = 0 := by
        ext x z; rw [blk K 0 1 x z, entry _ hKK]; simp
      simp only [K1, K2, K3, K4, transpose_neg, Matrix.mul_neg]
      exact add_eq_zero_iff_neg_eq.mp h01
    · ext y y'
      have := blkT K 0 0 y y'
      simp only [K1, K3, transpose_neg, neg_mul_neg] at this ⊢
      rw [this, entry _ hKt]; simp [Matrix.one_apply]
    · ext y y'
      have := blkT K 1 1 y y'
      simp only [K2, K4] at this ⊢
      rw [this, entry _ hKt]; simp [Matrix.one_apply]
    · have h01 : (Kb K 0 0)ᵀ * Kb K 0 1 + (Kb K 1 0)ᵀ * Kb K 1 1 = 0 := by
        ext y y'; rw [blkT K 0 1 y y', entry _ hKt]; simp
      simp only [K1, K2, K3, K4, transpose_neg, Matrix.neg_mul]
      exact eq_neg_iff_add_eq_zero.mpr h01
    · intro x; simp [C1, Paley.chi_zero]
    · intro x; simp [C4, Paley.chi_zero]
    · intro x y hxy
      have hne : (σ x : F) - σ y ≠ 0 := by
        rw [sub_ne_zero]; intro h; exact hxy (σ.injective (Subtype.ext h))
      simp only [C1, Matrix.of_apply]
      rcases Paley.chi_pm hne with h | h <;> rw [h] <;> norm_num
    · intro x y hxy
      have hne : (τ x : F) - τ y ≠ 0 := by
        rw [sub_ne_zero]; intro h; exact hxy (τ.injective (Subtype.ext h))
      simp only [C4, Matrix.of_apply]
      exact Paley.chi_pm hne
    · intro x y
      exact Paley.chi_pm (sub_ne_zero.mpr (sq_ne_nsq x y))
    · intro x y
      simp only [K3, Kb, Matrix.neg_apply, Matrix.of_apply]
      rcases hKpm (1, x) (0, y) with h | h <;> rw [h] <;> norm_num
  have hG := miy_gram hyp
  have hP := miy_pm hyp
  have hcard : Fintype.card (Fin 4 × Option (Fin 2 × Fin m)) = 4 * (2 * m + 1) := by
    simp [Fintype.card_prod, Fintype.card_option]
  have := Paley.hadamardExists_of _ hP (by rw [hcard]; exact hG)
  rw [hcard, hm] at this
  exact this

theorem miyamoto_pp {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (h1 : p ^ k % 4 = 1)
    (hH : Paley.HadamardExists (p ^ k - 1)) : Paley.HadamardExists (4 * p ^ k) := by
  haveI := Fact.mk hp
  classical
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk]
  have := miyamoto_hadamard (F := GaloisField p k) (by rw [hc]; exact h1) (by rw [hc]; exact hH)
  rwa [hc] at this

end Miyamoto
