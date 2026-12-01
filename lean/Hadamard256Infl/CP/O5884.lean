import Hadamard256Infl.CPatchDict
import Hadamard256Infl.Steps
import Hadamard256Infl.PaleyKit
import Hadamard256Infl.R6Common

open Hadamard128 Matrix

namespace Hadamard256

set_option maxRecDepth 100000

/-! Order 5884 = 764 + 10·(513 - 1): exact Paley GS seed (q = 191), group-circulant patch (t = 10).
  Data: m256/infl_export/cp_5884.json (kit constructors, exported). -/

instance fact5884 : Fact (Nat.Prime 191) := ⟨by norm_num⟩

def sw5884_arr : Array (Array ℤ) := #[inflToArr "+++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++", inflToArr "++++-++-+++++++++-+---++-++-+++++-+-+++-++--++-++++++++++--++-+++++-+++++++++++++++-+-++-++++---+++----++-+++++----+-+-+-++-++-+-++++++-+-++++---+--+++-+++++-++++-++-+++++++-+--+-+++--++++-++", inflToArr "+-+-----+++-++--------++----++----+-----+---++-+++++-++-+--++-++++-----++++-+-++-++---++-+-++----+-----++-+--++----+-+-+----+--+-+-++++---+-++---+--+---+----------++--+++++--+----+-+-----+-+-", inflToArr "++---++-++---+-------+---+----+-+-+-+---+----+--++--+-+--++------+---+--------++------+-+---+-+--+-+---+-+-+----++-------+---++------++-++----++--+---++-++--+--+---------+------++-+-++-------"]
def sv5884 (k : Fin 4) (z : ZMod 191) : ℤ := (sw5884_arr.getD k.val #[]).getD z.val 0
theorem svpm5884 : ∀ k z, sv5884 k z = 1 ∨ sv5884 k z = -1 := by native_decide
theorem svcorr5884 : ∀ u : ZMod 191, u ≠ 0 → ((corrW sv5884 u : ℤ) : ZMod 256) = 0 := by native_decide
def kidxGS5884 (q : ℕ) (i : ℕ) : Fin 4 × ZMod q := (⟨(i / q) % 4, Nat.mod_lt _ (by norm_num)⟩, ((i % q : ℕ) : ZMod q))

abbrev Gc5884 := (ZMod 19) × (ZMod 3 × ZMod 3 × ZMod 3)
def ws5884_arr : Array (Array ℤ) := #[inflToArr "---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------", inflToArr "+-++++----+---+--+++-+-++-+---------------------------++++++++++++++++++++++++++++++++++++++++++++++++++++++------------------------------------------------------------------------------------------------------------+++++++++++++++++++++++++++---------------------------+++++++++++++++++++++++++++---------------------------++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++------------------------------------------------------+++++++++++++++++++++++++++"]
def ws5884 (a : Fin 2) (x : Gc5884) : ℤ := ((ws5884_arr.getD a.val #[]).getD (x.1.val * 27 + (x.2.1.val + 3 * x.2.2.1.val + 9 * x.2.2.2.val)) 0)
def cf5884 (i j : Fin 10) : ℤ := (#[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1] : Array ℤ).getD (i.val * 10 + j.val) 0
def sg5884 (i j : Fin 10) : Fin 2 := ⟨(#[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] : Array ℕ).getD (i.val * 10 + j.val) 0 % 2, Nat.mod_lt _ (by norm_num)⟩
abbrev kc5884 : Fin 10 → Fin 10 → Gc5884 → ℤ := dk ws5884 cf5884 sg5884
def Af5884 (i j : Fin 10) : ℤ := (#[-1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1] : Array ℤ).getD (i.val * 10 + j.val) 0
def Ac5884 : Matrix (Fin 10) (Fin 10) ℤ := of Af5884
def Lc5884 (i j : Fin 10) : ℤ := (#[-4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] : Array ℤ).getD (i.val * 10 + j.val) 0
def rows5884 (k : Fin 10) : Fin 4 × ZMod 191 := kidxGS5884 191 ((#[169, 444, 0, 163, 335, 427, 392, 502, 32, 438] : Array ℕ).getD k.val 0)
def cols5884 (k : Fin 10) : Fin 4 × ZMod 191 := kidxGS5884 191 ((#[248, 723, 17, 315, 398, 319, 599, 238, 350, 43] : Array ℕ).getD k.val 0)
def al5884 (x : Fin 4 × ZMod 191) : ℤ := ((List.finRange 10).find? (fun k => rows5884 k = x)).elim 1 (fun k => (#[-1, -1, 1, -1, 1, -1, -1, -1, -1, 1] : Array ℤ).getD k.val 1)
def be5884 (x : Fin 4 × ZMod 191) : ℤ := ((List.finRange 10).find? (fun k => cols5884 k = x)).elim 1 (fun k => (#[1, -1, -1, -1, -1, 1, -1, 1, -1, -1] : Array ℤ).getD k.val 1)

theorem cardG5884 : Fintype.card Gc5884 = 513 := by simp [Fintype.card_prod, ZMod.card]
theorem kpm5884 : ∀ i j z, kc5884 i j z = 1 ∨ kc5884 i j z = -1 := by native_decide
theorem kL5884 : ∀ i j, ∑ z, kc5884 i j z - Ac5884 i j = 128 * Lc5884 i j := by native_decide
theorem kLrow5884 : ∀ i, Even (∑ j, Lc5884 i j) := by native_decide
theorem kchk5884 : ∀ u : Gc5884, checkU ws5884 cf5884 sg5884 Ac5884 764 u = true := by native_decide
theorem kloc5884 : ∀ i j (u : Gc5884), ((∑ l, xcorr (kc5884 i l) (kc5884 j l) u : ℤ) : ZMod 256) =
    ((Ac5884 * (Ac5884)ᵀ) i j : ZMod 256) - (if i = j then (764 : ZMod 256) else 0) +
      (if u = 0 ∧ i = j then (764 : ZMod 256) else 0) := hloc_of_check ws5884 cf5884 sg5884 Ac5884 764 kchk5884
theorem rinj5884 : ∀ a b, rows5884 a = rows5884 b → a = b := by native_decide
theorem cinj5884 : ∀ a b, cols5884 a = cols5884 b → a = b := by native_decide
theorem alpm5884 : ∀ x, al5884 x = 1 ∨ al5884 x = -1 := by native_decide
theorem bepm5884 : ∀ x, be5884 x = 1 ∨ be5884 x = -1 := by native_decide
theorem corner5884 : ∀ k l, al5884 (rows5884 k) * ((fun _ : ℕ => patch4 sv5884) 191 (rows5884 k) (cols5884 l) : ℤ) * be5884 (cols5884 l) = Af5884 k l := by native_decide

/-- **MH_256(5884)** (Paley GS seed q = 191, group-circulant patch t = 10, p = 513). -/
theorem mh5884 : MHExists 256 5884 := by
  have hseed := corner_select_gen ((fun _ : ℕ => patch4 sv5884) 191) (gs4_isMH sv5884 svpm5884 svcorr5884) (by simp [Fintype.card_prod, ZMod.card] : Fintype.card _ = 764)
    (by norm_num : 10 ≤ 764) (rows5884) (cols5884) (fun a b h => rinj5884 a b h) (fun a b h => cinj5884 a b h)
    (al5884) (be5884) alpm5884 bepm5884 (Ac5884) corner5884
  have h := cpatch_step (G := Gc5884) (ρ := Fin (764 - 10)) (Ac5884) (kc5884) 764 kpm5884 kloc5884 (Lc5884) kL5884 kLrow5884
    (by rw [Fintype.card_fin]; decide) (by rw [cardG5884]; norm_num) (by simp)
    (by rw [cardG5884]; simp only [Fintype.card_fin]; decide) hseed
  rw [cardG5884] at h
  simpa using h

end Hadamard256
