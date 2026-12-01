import Hadamard256Infl.Steps
import Hadamard256Infl.CP.O5308

/-!
# Dyadic chains 6332 and 12476

Each is two dyadic rank-8 inflation steps (`t = 8`, `p = 129`, the patch of 5308):
* 6332  : Paley I q = 4283 (order 4284) → 5308 → 6332;
* 12476 : Paley I q = 10427 (order 10428) → 11452 → 12476.
Step 1 uses `cpatch_isMH` (the specific inflated matrix is `MH_256`); the step-2 seed corner sits
inside the patch at shift 0: rows `(k, 0)`, columns `(c2 l, 0)` with column signs `cs2`.
-/

open Hadamard128 Matrix

namespace Hadamard256

/-- Step-2 corner columns and signs (`m256/infl_export/chain_corners.json`). -/
def c2 (l : Fin 8) : Fin 8 := ⟨(l.val + 4) % 8, Nat.mod_lt _ (by norm_num)⟩
def cs2 (j : Fin 8) : ℤ := if j.val < 4 then -1 else 1

theorem corner2_dy : ∀ k l : Fin 8, kc5308 k (c2 l) 0 * cs2 (c2 l) = Af5308 k l := by native_decide

theorem kloc_dy (s : ℕ) (hs : (s : ZMod 256) = (4284 : ZMod 256)) :
    ∀ i j (u : Gc5308), ((∑ l, xcorr (kc5308 i l) (kc5308 j l) u : ℤ) : ZMod 256) =
      ((Ac5308 * (Ac5308)ᵀ) i j : ZMod 256) - (if i = j then (s : ZMod 256) else 0) +
        (if u = 0 ∧ i = j then (s : ZMod 256) else 0) := by
  intro i j u; rw [hs]; exact kloc5308 i j u

theorem c2_inj : ∀ a b : Fin 8, c2 a = c2 b → a = b := by decide

lemma cs2_pm {ρ : Type*} (x : (Fin 8 × Gc5308) ⊕ ρ) :
    (match x with | Sum.inl (j, _) => cs2 j | Sum.inr _ => 1) = 1 ∨
      (match x with | Sum.inl (j, _) => cs2 j | Sum.inr _ => (1 : ℤ)) = -1 := by
  rcases x with ⟨j, _⟩ | _
  · simp only [cs2]; split_ifs <;> simp
  · simp

/-- The second dyadic step from any `MH_256` matrix `H1` obtained as a first dyadic step. -/
theorem dyadic_second {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (B : Matrix (Fin 8) ρ ℤ)
    (C : Matrix ρ (Fin 8) ℤ) (D : Matrix ρ ρ ℤ) (s1 : ℕ)
    (hcard1 : Fintype.card ((Fin 8 × Gc5308) ⊕ ρ) = s1) (h8 : 8 ≤ s1)
    (hs1 : (s1 : ZMod 256) = (4284 : ZMod 256))
    (hcardN : ((8 * 129 + (s1 - 8) : ℕ) : ZMod 256) = (s1 : ZMod 256))
    (h1 : IsMH 256 (inflate (cpatch kc5308) B C D)) :
    MHExists 256 (8 * 129 + (s1 - 8)) := by
  have hseed := corner_select_gen _ h1 hcard1 h8
    (fun k => Sum.inl (k, 0)) (fun l => Sum.inl (c2 l, 0))
    (fun a b h => by simpa using h)
    (fun a b h => c2_inj a b (by simpa using h))
    (fun _ => 1) (fun x => match x with | Sum.inl (j, _) => cs2 j | Sum.inr _ => 1)
    (fun _ => Or.inl rfl) cs2_pm Ac5308
    (fun k l => by
      simp only [inflate, fromBlocks_apply₁₁, cpatch, of_apply, sub_self, one_mul]
      exact corner2_dy k l)
  have h := cpatch_step (G := Gc5308) (ρ := Fin (s1 - 8)) Ac5308 kc5308 s1 kpm5308
    (kloc_dy s1 hs1) Lc5308 kL5308 kLrow5308 (by rw [Fintype.card_fin]; decide)
    (by rw [cardG5308]; norm_num) (by simp only [Fintype.card_fin]; omega)
    (by rw [cardG5308]; simp only [Fintype.card_fin]; exact hcardN) hseed
  rw [cardG5308] at h
  simpa using h

/-- First dyadic step on a kit Paley I seed (`cpatch_isMH`), corner data as for 5308. -/
theorem mh6332 : MHExists 256 6332 := by
  obtain ⟨B, C, D, hH⟩ := corner_select_gen (kitI 4283) (kitI_isMH 4283 (by norm_num) 256)
    (by simp [ZMod.card] : Fintype.card _ = 4284) (by norm_num : 8 ≤ 4284) (rows5308) (cols5308)
    (fun a b h => rinj5308 a b h) (fun a b h => cinj5308 a b h) (al5308) (be5308) alpm5308 bepm5308
    (Ac5308) corner5308
  have h1 := cpatch_isMH (G := Gc5308) (ρ := Fin (4284 - 8)) Ac5308 kc5308 4284 kpm5308 kloc5308
    Lc5308 kL5308 kLrow5308 (by rw [Fintype.card_fin]; decide) (by rw [cardG5308]; norm_num)
    (by simp) (by rw [cardG5308]; simp only [Fintype.card_fin]; decide) B C D hH
  have h := dyadic_second B C D 5308
    (by simp [Fintype.card_sum, Fintype.card_prod, cardG5308]) (by norm_num) (by decide) (by decide) h1
  simpa using h

/-! 12476: step-1 seed corner on the kit Paley I matrix for q = 10427. -/

instance fact10427 : Fact (Nat.Prime 10427) := ⟨by norm_num⟩

def rows12476 (k : Fin 8) : Option (ZMod 10427) := kidxI 10427 k.val
def cols12476 (k : Fin 8) : Option (ZMod 10427) :=
  kidxI 10427 ((#[0, 31, 180, 172, 297, 178, 6, 1] : Array ℕ).getD k.val 0)

theorem rinj12476 : ∀ a b, rows12476 a = rows12476 b → a = b := by native_decide
theorem cinj12476 : ∀ a b, cols12476 a = cols12476 b → a = b := by native_decide
theorem corner12476 : ∀ k l, 1 * (kitI 10427 (rows12476 k) (cols12476 l) : ℤ) * 1 = Af5308 k l := by
  native_decide

theorem mh12476 : MHExists 256 12476 := by
  obtain ⟨B, C, D, hH⟩ := corner_select_gen (kitI 10427) (kitI_isMH 10427 (by norm_num) 256)
    (by simp [ZMod.card] : Fintype.card _ = 10428) (by norm_num : 8 ≤ 10428) rows12476 cols12476
    (fun a b h => rinj12476 a b h) (fun a b h => cinj12476 a b h) (fun _ => 1) (fun _ => 1)
    (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) Ac5308 corner12476
  have h1 := cpatch_isMH (G := Gc5308) (ρ := Fin (10428 - 8)) Ac5308 kc5308 10428 kpm5308
    (kloc_dy 10428 (by decide)) Lc5308 kL5308 kLrow5308 (by rw [Fintype.card_fin]; decide)
    (by rw [cardG5308]; norm_num) (by simp) (by rw [cardG5308]; simp only [Fintype.card_fin]; decide)
    B C D hH
  have h := dyadic_second B C D 11452
    (by simp [Fintype.card_sum, Fintype.card_prod, cardG5308]) (by norm_num) (by decide) (by decide) h1
  simpa using h

end Hadamard256
