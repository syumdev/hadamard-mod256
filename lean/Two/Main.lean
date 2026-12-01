import Two.Ledger
import Two.GSWords
import Two.PaleyTwo
import Two.MiyamotoTwo
import Two.CWTwo
import Two.DenseAll
import Two.InflAll

/-!
# The two-sided universal M256 theorem

`universal256_two : ∀ L, 0 < L → MH2Exists 256 (4 * L)`: for every `L ≥ 1` there is a `±1`
matrix `H` of order `4L` with **both** `H Hᵀ ≡ 4L·I` and `Hᵀ H ≡ 4L·I (mod 256)`.

Assembly: `universal256_two_of` (two-sided composition with the transformed couplings `Qof`,
two-sided normalization, residue induction and Sylvester tensor step) plus two-sided proofs of
all 1003 base orders, dispatched exactly like the row-only `universal256` (same order lists, same
kernel-checked partition `remainingOrders5_eq`):

* 97 modular GS words, 212 classical GS words: `checkGSN_sound2` on the existing certificates;
* 466 Paley I/II, 45 Miyamoto, 105 Cooper–Wallis: exact Hadamard matrices (`isMH2_of_exact`);
* 54 inflation / bordered / realification: `Two.InflAll.infl54_2`;
* 14 L4 GS/bordered certificates: `checkAbel_sound2`, `checkBord_sound2`;
* 8 + 2 dense matrices: exact re-checks `checkHad 0`.
-/

namespace Hadamard256

open Hadamard128

/-- Every base order has a two-sided `MH_256` matrix. -/
theorem base_two : ∀ n ∈ baseOrders256, MH2Exists 256 n := by
  intro n hn
  by_cases hg : n ∈ Words.gsOrders
  · exact Words.mh2_gs n hg
  have h1 : n ∈ remainingOrders256 := List.mem_filter.mpr ⟨hn, by simpa using hg⟩
  by_cases hp : n ∈ Paley.paleyOrders256
  · exact Paley.paley2_orders n hp
  by_cases hc : n ∈ ClassicalGS.classicalGSOrders
  · exact ClassicalGS.mh2_classical_gs n hc
  have h2 : n ∈ remainingOrders2 := List.mem_filter.mpr ⟨h1, by simp [hp, hc]⟩
  by_cases hi : n ∈ inflOrders
  · exact infl54_2 n hi
  have h3 : n ∈ remainingOrders3 := List.mem_filter.mpr ⟨h2, by simpa using hi⟩
  by_cases h4 : n ∈ L4.l4AllOrders
  · exact L4.l4_all_orders2 n h4
  by_cases h5 : n ∈ Miyamoto.l5Orders
  · exact Miyamoto.l5_orders2 n h5
  have h4' : n ∈ remainingOrders4 := List.mem_filter.mpr ⟨h3, by simp [h4, h5]⟩
  by_cases h6 : n ∈ Hadamard256CW.l6Orders
  · exact Hadamard256CW.l6_mh2 n h6
  have h5' : n ∈ remainingOrders5 := List.mem_filter.mpr ⟨h4', by simpa using h6⟩
  rw [remainingOrders5_eq] at h5'
  exact Dense.dense2_orders2 n h5'

/-- **The two-sided universal M256 theorem** (no hypotheses). -/
theorem universal256_two : ∀ L : ℕ, 0 < L → MH2Exists 256 (4 * L) :=
  universal256_two_of base_two

end Hadamard256
