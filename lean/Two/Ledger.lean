import Two.Composition
import Hadamard256.Main

/-!
# Two-sided M256 assembly

`universal_of_rules256_two`: same `2^s · odd` reduction as `Hadamard256.universal_of_rules256`,
with the two-sided residue induction and tensor step.  `universal256_two_of`: conditional only on
two-sided base orders (the 32 couplings are the same checked `IsCoupling` data; the transformed
couplings `Qof` are derived generically).
-/

namespace Hadamard256

open Hadamard128

theorem universal_of_rules256_two (rule : ∀ a, a < 256 → a % 8 = 4 → ResidueRule 256 a)
    (hF : ∀ a (ha : a < 256) (h8 : a % 8 = 4), ∀ j < (rule a ha h8).h, MH2Exists 256 (a + 256 * j)) :
    ∀ L, 0 < L → MH2Exists 256 (4 * L) := by
  intro L hL
  obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := L) (by omega)
  have ha : 4 * u % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h8 : 4 * u % 256 % 8 = 4 := by obtain ⟨t, rfl⟩ := hu; omega
  have hbase := residue_induction2 (rule _ ha h8) (hF _ ha h8) (4 * u / 256)
  rw [Nat.mod_add_div] at hbase
  have := mh2Exists_pow_two_mul hbase s
  convert this using 1; ring

/-- **Two-sided universal M256 theorem, conditional on the 1003 two-sided base obligations.** -/
theorem universal256_two_of (hBase : ∀ n ∈ baseOrders256, MH2Exists 256 n) :
    ∀ L, 0 < L → MH2Exists 256 (4 * L) :=
  universal_of_rules256_two ruleOf (fun a ha h8 j hj => hBase _ (baseOrders_mem a ha h8 j hj))

end Hadamard256
