import Two.L4Two
import Two.Dense.E1388
import Two.Dense.E1916
import Two.Dense.E2148
import Two.Dense.E2636
import Two.Dense.E3148
import Two.Dense.E3292
import Two.Dense.E3532
import Two.Dense.E8956
import Two.Dense.E6108
import Two.Dense.E9708
import L4.AllDense
import Hadamard256.Dense

/-! The 10 explicit dense matrices, re-checked *exactly* (`checkHad 0`), hence two-sided. -/

namespace Hadamard256.L4

theorem dense_orders2 : ∀ n ∈ denseOrders, Hadamard128.MH2Exists 256 n := by
  intro n hn
  simp only [denseOrders, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mh2X1388
  · exact mh2X1916
  · exact mh2X2148
  · exact mh2X2636
  · exact mh2X3148
  · exact mh2X3292
  · exact mh2X3532
  · exact mh2X8956

theorem l4_all_orders2 : ∀ n ∈ l4AllOrders, Hadamard128.MH2Exists 256 n := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact l4_orders2 n h
  · exact dense_orders2 n h

end Hadamard256.L4

namespace Hadamard256.Dense

theorem dense2_orders2 : ∀ n ∈ denseOrders2, Hadamard128.MH2Exists 256 n := by
  intro n hn
  simp only [denseOrders2, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl
  · exact mh2X6108
  · exact mh2X9708

end Hadamard256.Dense
