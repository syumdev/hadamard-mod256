import Hadamard256Infl.CPatchDict
import Hadamard256Infl.PaleyKit
import Hadamard256Infl.R6Common

open Hadamard128 Matrix

namespace Hadamard256

set_option maxRecDepth 100000

/-! Order 3004 = 1980 + 8·(129 - 1): exact Paley I seed (q = 1979), group-circulant patch (t = 8).
  Data: m256/infl_export/cp_3004.json (kit constructors, exported). -/

instance fact3004 : Fact (Nat.Prime 1979) := ⟨by norm_num⟩

abbrev Gc3004 := (ZMod 3) × (ZMod 43)
def ws3004_arr : Array (Array ℤ) := #[inflToArr "-------------------------------------------+++++++++++++++++++++++++++++++++++++++++++++--+-+--+++-+++++---+-+++-----+---++-+-++-", inflToArr "+++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++", inflToArr "+--------------------------------------------------------------------------------------------------------------------------------", inflToArr "-------------------------------------------+-++-+-++---+-----+++-+---+++++-+++--+-+--++++++++++++++++++++++++++++++++++++++++++++"]
def ws3004 (a : Fin 4) (x : Gc3004) : ℤ := ((ws3004_arr.getD a.val #[]).getD (x.1.val * 43 + x.2.val) 0)
def cf3004 (i j : Fin 8) : ℤ := (#[1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1] : Array ℤ).getD (i.val * 8 + j.val) 0
def sg3004 (i j : Fin 8) : Fin 4 := ⟨(#[0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 0, 2, 1, 2, 2, 0, 0, 0, 0, 2, 2, 1, 2, 0, 0, 0, 0, 2, 2, 2, 1, 1, 2, 2, 2, 3, 3, 3, 3, 2, 1, 2, 2, 3, 3, 3, 3, 2, 2, 1, 2, 3, 3, 3, 3, 2, 2, 2, 1, 3, 3, 3, 3] : Array ℕ).getD (i.val * 8 + j.val) 0 % 4, Nat.mod_lt _ (by norm_num)⟩
abbrev kc3004 : Fin 8 → Fin 8 → Gc3004 → ℤ := dk ws3004 cf3004 sg3004
def Af3004 (i j : Fin 8) : ℤ := (#[1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1] : Array ℤ).getD (i.val * 8 + j.val) 0
def Ac3004 : Matrix (Fin 8) (Fin 8) ℤ := of Af3004
def Lc3004 (i j : Fin 8) : ℤ := (#[0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1, -1, -1, -1, -1, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 0, 0] : Array ℤ).getD (i.val * 8 + j.val) 0
def rows3004 (k : Fin 8) : Option (ZMod 1979) := kidxI 1979 ((#[0, 1, 2, 3, 4, 5, 6, 7] : Array ℕ).getD k.val 0)
def cols3004 (k : Fin 8) : Option (ZMod 1979) := kidxI 1979 ((#[0, 13, 23, 85, 201, 245, 105, 303] : Array ℕ).getD k.val 0)
def al3004 (x : Option (ZMod 1979)) : ℤ := ((List.finRange 8).find? (fun k => rows3004 k = x)).elim 1 (fun k => (#[1, 1, 1, 1, 1, 1, 1, 1] : Array ℤ).getD k.val 1)
def be3004 (x : Option (ZMod 1979)) : ℤ := ((List.finRange 8).find? (fun k => cols3004 k = x)).elim 1 (fun k => (#[1, 1, 1, 1, 1, 1, 1, 1] : Array ℤ).getD k.val 1)

theorem cardG3004 : Fintype.card Gc3004 = 129 := by simp [Fintype.card_prod, ZMod.card]
theorem kpm3004 : ∀ i j z, kc3004 i j z = 1 ∨ kc3004 i j z = -1 := by native_decide
theorem kL3004 : ∀ i j, ∑ z, kc3004 i j z - Ac3004 i j = 128 * Lc3004 i j := by native_decide
theorem kLrow3004 : ∀ i, Even (∑ j, Lc3004 i j) := by native_decide
theorem kchk3004 : ∀ u : Gc3004, checkU ws3004 cf3004 sg3004 Ac3004 1980 u = true := by native_decide
theorem kloc3004 : ∀ i j (u : Gc3004), ((∑ l, xcorr (kc3004 i l) (kc3004 j l) u : ℤ) : ZMod 256) =
    ((Ac3004 * (Ac3004)ᵀ) i j : ZMod 256) - (if i = j then (1980 : ZMod 256) else 0) +
      (if u = 0 ∧ i = j then (1980 : ZMod 256) else 0) := hloc_of_check ws3004 cf3004 sg3004 Ac3004 1980 kchk3004
theorem rinj3004 : ∀ a b, rows3004 a = rows3004 b → a = b := by native_decide
theorem cinj3004 : ∀ a b, cols3004 a = cols3004 b → a = b := by native_decide
theorem alpm3004 : ∀ x, al3004 x = 1 ∨ al3004 x = -1 := by native_decide
theorem bepm3004 : ∀ x, be3004 x = 1 ∨ be3004 x = -1 := by native_decide
theorem corner3004 : ∀ k l, al3004 (rows3004 k) * (kitI 1979 (rows3004 k) (cols3004 l) : ℤ) * be3004 (cols3004 l) = Af3004 k l := by native_decide

/-- **MH_256(3004)** (Paley I seed q = 1979, group-circulant patch t = 8, p = 129). -/
theorem mh3004 : MHExists 256 3004 := by
  have hseed := corner_select_gen (kitI 1979) (kitI_isMH 1979 (by norm_num) 256) (by simp [ZMod.card] : Fintype.card _ = 1980)
    (by norm_num : 8 ≤ 1980) (rows3004) (cols3004) (fun a b h => rinj3004 a b h) (fun a b h => cinj3004 a b h)
    (al3004) (be3004) alpm3004 bepm3004 (Ac3004) corner3004
  have h := cpatch_step (G := Gc3004) (ρ := Fin (1980 - 8)) (Ac3004) (kc3004) 1980 kpm3004 kloc3004 (Lc3004) kL3004 kLrow3004
    (by rw [Fintype.card_fin]; decide) (by rw [cardG3004]; norm_num) (by simp)
    (by rw [cardG3004]; simp only [Fintype.card_fin]; decide) hseed
  rw [cardG3004] at h
  simpa using h

end Hadamard256
