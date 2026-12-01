-- Generated. Explicit-matrix certificates (L4Check.checkHad).
import L4.All
import L4.Dense.X1388
import L4.Dense.X1916
import L4.Dense.X2148
import L4.Dense.X2636
import L4.Dense.X3148
import L4.Dense.X3292
import L4.Dense.X3532
import L4.Dense.X8956

namespace Hadamard256.L4

def denseOrders : List ℕ := [1388, 1916, 2148, 2636, 3148, 3292, 3532, 8956]

theorem dense_orders : ∀ n ∈ denseOrders, Hadamard128.MHExists 256 n := by
  intro n hn
  simp only [denseOrders, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mhX1388
  · exact mhX1916
  · exact mhX2148
  · exact mhX2636
  · exact mhX3148
  · exact mhX3292
  · exact mhX3532
  · exact mhX8956

/-- All classical base orders discharged by Track L4. -/
def l4AllOrders : List ℕ := l4Orders ++ denseOrders

theorem l4_all_orders : ∀ n ∈ l4AllOrders, Hadamard128.MHExists 256 n := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact l4_orders n h
  · exact dense_orders n h

end Hadamard256.L4
