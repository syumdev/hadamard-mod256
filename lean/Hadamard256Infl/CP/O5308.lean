import Hadamard256Infl.CPatchDict
import Hadamard256Infl.PaleyKit
import Hadamard256Infl.R6Common

open Hadamard128 Matrix

namespace Hadamard256

set_option maxRecDepth 100000

/-! Order 5308 = 4284 + 8·(129 - 1): exact Paley I seed (q = 4283), group-circulant patch (t = 8).
  Data: m256/infl_export/cp_5308.json (kit constructors, exported). -/

instance fact5308 : Fact (Nat.Prime 4283) := ⟨by norm_num⟩

abbrev Gc5308 := (ZMod 3) × (ZMod 43)
def ws5308_arr : Array (Array ℤ) := #[inflToArr "-------------------------------------------+++++++++++++++++++++++++++++++++++++++++++++--+-+--+++-+++++---+-+++-----+---++-+-++-", inflToArr "+++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++", inflToArr "+--------------------------------------------------------------------------------------------------------------------------------", inflToArr "-------------------------------------------+-++-+-++---+-----+++-+---+++++-+++--+-+--++++++++++++++++++++++++++++++++++++++++++++"]
def ws5308 (a : Fin 4) (x : Gc5308) : ℤ := ((ws5308_arr.getD a.val #[]).getD (x.1.val * 43 + x.2.val) 0)
def cf5308 (i j : Fin 8) : ℤ := (#[1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1] : Array ℤ).getD (i.val * 8 + j.val) 0
def sg5308 (i j : Fin 8) : Fin 4 := ⟨(#[0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 0, 2, 1, 2, 2, 0, 0, 0, 0, 2, 2, 1, 2, 0, 0, 0, 0, 2, 2, 2, 1, 1, 2, 2, 2, 3, 3, 3, 3, 2, 1, 2, 2, 3, 3, 3, 3, 2, 2, 1, 2, 3, 3, 3, 3, 2, 2, 2, 1, 3, 3, 3, 3] : Array ℕ).getD (i.val * 8 + j.val) 0 % 4, Nat.mod_lt _ (by norm_num)⟩
abbrev kc5308 : Fin 8 → Fin 8 → Gc5308 → ℤ := dk ws5308 cf5308 sg5308
def Af5308 (i j : Fin 8) : ℤ := (#[1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1] : Array ℤ).getD (i.val * 8 + j.val) 0
def Ac5308 : Matrix (Fin 8) (Fin 8) ℤ := of Af5308
def Lc5308 (i j : Fin 8) : ℤ := (#[0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, -1, -1, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 0, 0] : Array ℤ).getD (i.val * 8 + j.val) 0
def rows5308 (k : Fin 8) : Option (ZMod 4283) := kidxI 4283 ((#[0, 1, 2, 3, 4, 5, 6, 7] : Array ℕ).getD k.val 0)
def cols5308 (k : Fin 8) : Option (ZMod 4283) := kidxI 4283 ((#[0, 229, 115, 158, 34, 630, 6, 1] : Array ℕ).getD k.val 0)
def al5308 (x : Option (ZMod 4283)) : ℤ := ((List.finRange 8).find? (fun k => rows5308 k = x)).elim 1 (fun k => (#[1, 1, 1, 1, 1, 1, 1, 1] : Array ℤ).getD k.val 1)
def be5308 (x : Option (ZMod 4283)) : ℤ := ((List.finRange 8).find? (fun k => cols5308 k = x)).elim 1 (fun k => (#[1, 1, 1, 1, 1, 1, 1, 1] : Array ℤ).getD k.val 1)

theorem cardG5308 : Fintype.card Gc5308 = 129 := by simp [Fintype.card_prod, ZMod.card]
theorem kpm5308 : ∀ i j z, kc5308 i j z = 1 ∨ kc5308 i j z = -1 := by native_decide
theorem kL5308 : ∀ i j, ∑ z, kc5308 i j z - Ac5308 i j = 128 * Lc5308 i j := by native_decide
theorem kLrow5308 : ∀ i, Even (∑ j, Lc5308 i j) := by native_decide
theorem kchk5308 : ∀ u : Gc5308, checkU ws5308 cf5308 sg5308 Ac5308 4284 u = true := by native_decide
theorem kloc5308 : ∀ i j (u : Gc5308), ((∑ l, xcorr (kc5308 i l) (kc5308 j l) u : ℤ) : ZMod 256) =
    ((Ac5308 * (Ac5308)ᵀ) i j : ZMod 256) - (if i = j then (4284 : ZMod 256) else 0) +
      (if u = 0 ∧ i = j then (4284 : ZMod 256) else 0) := hloc_of_check ws5308 cf5308 sg5308 Ac5308 4284 kchk5308
theorem rinj5308 : ∀ a b, rows5308 a = rows5308 b → a = b := by native_decide
theorem cinj5308 : ∀ a b, cols5308 a = cols5308 b → a = b := by native_decide
theorem alpm5308 : ∀ x, al5308 x = 1 ∨ al5308 x = -1 := by native_decide
theorem bepm5308 : ∀ x, be5308 x = 1 ∨ be5308 x = -1 := by native_decide
theorem corner5308 : ∀ k l, al5308 (rows5308 k) * (kitI 4283 (rows5308 k) (cols5308 l) : ℤ) * be5308 (cols5308 l) = Af5308 k l := by native_decide

/-- **MH_256(5308)** (Paley I seed q = 4283, group-circulant patch t = 8, p = 129). -/
theorem mh5308 : MHExists 256 5308 := by
  have hseed := corner_select_gen (kitI 4283) (kitI_isMH 4283 (by norm_num) 256) (by simp [ZMod.card] : Fintype.card _ = 4284)
    (by norm_num : 8 ≤ 4284) (rows5308) (cols5308) (fun a b h => rinj5308 a b h) (fun a b h => cinj5308 a b h)
    (al5308) (be5308) alpm5308 bepm5308 (Ac5308) corner5308
  have h := cpatch_step (G := Gc5308) (ρ := Fin (4284 - 8)) (Ac5308) (kc5308) 4284 kpm5308 kloc5308 (Lc5308) kL5308 kLrow5308
    (by rw [Fintype.card_fin]; decide) (by rw [cardG5308]; norm_num) (by simp)
    (by rw [cardG5308]; simp only [Fintype.card_fin]; decide) hseed
  rw [cardG5308] at h
  simpa using h

end Hadamard256
