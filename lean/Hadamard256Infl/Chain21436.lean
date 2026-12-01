import Hadamard256Infl.Steps
import Hadamard256Infl.PaleyKit
import Hadamard256Infl.PaleySeed
import Hadamard256Infl.R6.P7_439_188_0_58_0_510
import Hadamard256Infl.R6.P11_163_188_58_154_0_154

/-! Iterated inflation 21436: Paley I seed q = 1979 (order 1980) → rank-4 step over F_7 × F_439
(order 14268) → rank-4 step over F_11 × F_163 (order 21436).  The second seed corner is the patch
corner at the zero shift, rows/columns `(k, 0)`, which equals `cornerA4`. -/

open Hadamard128 Matrix

namespace Hadamard256

def A4f (k l : Fin 4) : ℤ := cornerA4 k l

theorem corner0_21436 : ∀ k l : Fin 4, patch4 w_7_439_188_0_58_0_510 (k, 0) (l, 0) = A4f k l := by
  native_decide

theorem mh21436 : MHExists 256 21436 := by
  obtain ⟨H, hpm, hex⟩ := hadI 1979 1980 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B, C, D, hH⟩ := exact_corner4 H hpm hex (by norm_num)
  have hs1 : ((1980 : ℕ) : ZMod 256) = (188 : ZMod 256) := by decide
  have h1 := rank4_isMH w_7_439_188_0_58_0_510 pm_7_439_188_0_58_0_510 1980
    (by rw [hs1]; exact corr_7_439_188_0_58_0_510) sum_7_439_188_0_58_0_510
    (by rw [card_7_439_188_0_58_0_510]; norm_num) (by rw [card_7_439_188_0_58_0_510]; decide)
    (by norm_num) B C D hH
  have hcard : Fintype.card ((Fin 4 × G_7_439_188_0_58_0_510) ⊕ Fin (1980 - 4)) = 14268 := by
    simp [Fintype.card_sum, Fintype.card_prod, card_7_439_188_0_58_0_510]
  have hseed := corner_select_gen _ h1 hcard (by norm_num : 4 ≤ 14268)
    (fun k => Sum.inl (k, 0)) (fun k => Sum.inl (k, 0))
    (fun a b h => by simpa using h) (fun a b h => by simpa using h)
    (fun _ => 1) (fun _ => 1) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) cornerA4
    (fun k l => by
      simp only [inflate, fromBlocks_apply₁₁, one_mul, mul_one]
      exact corner0_21436 k l)
  have hs2 : ((14268 : ℕ) : ZMod 256) = (188 : ZMod 256) := by decide
  have h2 := rank4_step w_11_163_188_58_154_0_154 pm_11_163_188_58_154_0_154 14268
    (by rw [hs2]; exact corr_11_163_188_58_154_0_154) sum_11_163_188_58_154_0_154
    (by rw [card_11_163_188_58_154_0_154]; norm_num) (by rw [card_11_163_188_58_154_0_154]; decide)
    (by norm_num) hseed
  rw [card_11_163_188_58_154_0_154] at h2
  exact h2

end Hadamard256
