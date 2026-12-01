import Hadamard256.Couplings
import Hadamard256.GSWitnesses
import Hadamard256.ClassicalGSAll
import Paley.Instances
import Hadamard256Infl.Final
import L4.AllDense
import Miyamoto.Instances
import CW.All
import Hadamard256.Dense

/-!
# The universal M256 theorem (conditional forms)

* `universal256_of`: the only hypothesis is `MH_256(n)` for each of the 1003 base orders.
  Ledger arithmetic (kernel `decide`) and the 32 couplings (`native_decide`) are discharged.
* `universal256_of_remaining`: additionally discharges the 97 base orders certified by
  Goethals–Seidel words (`Words.gsOrders`); the hypothesis is `MH_256(n)` for the base orders in
  `remainingOrders256` only.

* `universal256_of_remaining2`: additionally discharges the Paley I/II classical orders and the
  classical orders with GS-word certificates; the hypothesis is `MH_256(n)` for `remainingOrders2`.

* `universal256_of_remaining3`: additionally discharges the 54 inflation / bordered / realification
  witnesses (Track L3, `infl54`); every order left in `remainingOrders3` is classical.

* `universal256_of_remaining4`: additionally discharges Track L4 (22 orders) and Track L5
  (Miyamoto I, 45 orders).

* `universal256_of_remaining5`: additionally discharges Track L6 (Cooper–Wallis, 105 orders);
  `remainingOrders5 = [6108, 9708]`.
* `universal256`: **unconditional**; 6108 and 9708 are discharged by explicit dense matrices
  (`Hadamard256.Dense`).

In the conditional theorems the remaining base orders are an explicit hypothesis; `universal256` has none.
-/

namespace Hadamard256

open Hadamard128

/-- Build the residue rule for `a` from the checked couplings. -/
noncomputable def ruleOf (a : ℕ) (ha : a < 256) (h8 : a % 8 = 4) : ResidueRule 256 a :=
  have hl := ledger_arith a ha h8
  { b := rowB a, d := rowD a, h := rowH a,
    hd := hl.1, hda := hl.2.1, hT := hl.2.2.1, h_pos := hl.2.2.2.1, h_le := hl.2.2.2.2,
    a_nz := natCast_ne_zero_256 ha h8,
    P := (coupling_exists a ha h8).choose, hP := (coupling_exists a ha h8).choose_spec }

/-- **Universal M256 theorem, conditional on the 1003 finite base obligations.** -/
theorem universal256_of (hBase : ∀ n ∈ baseOrders256, MHExists 256 n) :
    ∀ L, 0 < L → MHExists 256 (4 * L) :=
  universal_of_rules256 ruleOf (fun a ha h8 j hj => hBase _ (baseOrders_mem a ha h8 j hj))

/-- Base orders not discharged in Lean by a GS-word certificate. -/
def remainingOrders256 : List ℕ := baseOrders256.filter (fun n => n ∉ Words.gsOrders)

/-- **Universal M256 theorem, conditional only on the base orders in `remainingOrders256`.** -/
theorem universal256_of_remaining (h : ∀ n ∈ remainingOrders256, MHExists 256 n) :
    ∀ L, 0 < L → MHExists 256 (4 * L) := by
  refine universal256_of (fun n hn => ?_)
  by_cases hg : n ∈ Words.gsOrders
  · exact Words.mh_gs n hg
  · exact h n (List.mem_filter.mpr ⟨hn, by simpa using hg⟩)

theorem remainingOrders_length : remainingOrders256.length = 906 := by decide +kernel

/-- Base orders discharged neither by GS words (modular or classical) nor by Paley I/II. -/
def remainingOrders2 : List ℕ :=
  remainingOrders256.filter (fun n => n ∉ Paley.paleyOrders256 ∧ n ∉ ClassicalGS.classicalGSOrders)

/-- **Universal M256 theorem, conditional only on the base orders in `remainingOrders2`.**
Paley I/II (`Paley.paley_orders`, standard axioms only) and the classical GS-word certificates
(`ClassicalGS.mh_classical_gs`) are discharged in addition to the 97 modular GS witnesses. -/
theorem universal256_of_remaining2 (h : ∀ n ∈ remainingOrders2, MHExists 256 n) :
    ∀ L, 0 < L → MHExists 256 (4 * L) := by
  refine universal256_of_remaining (fun n hn => ?_)
  by_cases hp : n ∈ Paley.paleyOrders256
  · exact Paley.paley_orders n hp
  by_cases hc : n ∈ ClassicalGS.classicalGSOrders
  · exact ClassicalGS.mh_classical_gs n hc
  exact h n (List.mem_filter.mpr ⟨hn, by simp [hp, hc]⟩)

/-- Base orders left after also removing the 54 inflation / bordered / realification witnesses. -/
def remainingOrders3 : List ℕ := remainingOrders2.filter (fun n => n ∉ inflOrders)

/-- **Universal M256 theorem, conditional only on the base orders in `remainingOrders3`.**
Adds Track L3's `infl54` (all 54 inflation, bordered and realification witnesses) to
`universal256_of_remaining2`.  Every order left in `remainingOrders3` is a classical
(ordinary Hadamard) input. -/
theorem universal256_of_remaining3 (h : ∀ n ∈ remainingOrders3, MHExists 256 n) :
    ∀ L, 0 < L → MHExists 256 (4 * L) := by
  refine universal256_of_remaining2 (fun n hn => ?_)
  by_cases hi : n ∈ inflOrders
  · exact infl54 n hi
  · exact h n (List.mem_filter.mpr ⟨hn, by simpa using hi⟩)

/-- Every remaining order is classified `classical existence` in the index. -/
theorem remainingOrders3_classical : ∀ n ∈ remainingOrders3, n ∈ Data.classical := by
  decide +kernel

/-- Base orders left after also removing Track L4 (`L4.l4AllOrders`, 22) and Track L5 (Miyamoto I,
`Miyamoto.l5Orders`, 45). -/
def remainingOrders4 : List ℕ :=
  remainingOrders3.filter (fun n => n ∉ L4.l4AllOrders ∧ n ∉ Miyamoto.l5Orders)

/-- **Universal M256 theorem, conditional only on the base orders in `remainingOrders4`.** -/
theorem universal256_of_remaining4 (h : ∀ n ∈ remainingOrders4, MHExists 256 n) :
    ∀ L, 0 < L → MHExists 256 (4 * L) := by
  refine universal256_of_remaining3 (fun n hn => ?_)
  by_cases h4 : n ∈ L4.l4AllOrders
  · exact L4.l4_all_orders n h4
  by_cases h5 : n ∈ Miyamoto.l5Orders
  · exact Miyamoto.l5_orders n h5
  exact h n (List.mem_filter.mpr ⟨hn, by simp [h4, h5]⟩)

/-- Base orders left after also removing Track L6 (Cooper–Wallis, `Hadamard256CW.l6Orders`, 105). -/
def remainingOrders5 : List ℕ := remainingOrders4.filter (fun n => n ∉ Hadamard256CW.l6Orders)

/-- **Universal M256 theorem, conditional only on the base orders in `remainingOrders5`.** -/
theorem universal256_of_remaining5 (h : ∀ n ∈ remainingOrders5, MHExists 256 n) :
    ∀ L, 0 < L → MHExists 256 (4 * L) := by
  refine universal256_of_remaining4 (fun n hn => ?_)
  by_cases h6 : n ∈ Hadamard256CW.l6Orders
  · exact Hadamard256CW.l6_mh n h6
  · exact h n (List.mem_filter.mpr ⟨hn, by simpa using h6⟩)

/-- The only base orders left after Track L6 are 6108 and 9708 (kernel computation). -/
theorem remainingOrders5_eq : remainingOrders5 = Dense.denseOrders2 := by decide +kernel

/-- **The universal M256 theorem.**  For every `L ≥ 1` there is a `±1` matrix `H` of order `4L`
with `H Hᵀ ≡ 4L · I (mod 256)`.  No hypotheses: every finite base obligation is discharged in
Lean (see `README.md` for the trusted base: standard axioms plus documented `native_decide`
certificate checks). -/
theorem universal256 : ∀ L : ℕ, 0 < L → MHExists 256 (4 * L) :=
  universal256_of_remaining5 (fun n hn => Dense.dense_orders2 n (remainingOrders5_eq ▸ hn))

end Hadamard256
