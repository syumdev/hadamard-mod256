-- Exact (modulus 0) re-check of the L4 dense matrix of order 3148; data B3148 from L4/Dense/X3148.lean.
import Two.DenseSound
import L4.Dense.X3148

namespace Hadamard256.L4

theorem checkE3148 : L4Check.checkHad 0 3148 B3148 = true := by native_decide

theorem mh2X3148 : Hadamard128.MH2Exists 256 3148 := checkHad0_sound2 256 3148 B3148 checkE3148

end Hadamard256.L4
