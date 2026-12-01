-- Exact (modulus 0) re-check of the L4 dense matrix of order 2148; data B2148 from L4/Dense/X2148.lean.
import Two.DenseSound
import L4.Dense.X2148

namespace Hadamard256.L4

theorem checkE2148 : L4Check.checkHad 0 2148 B2148 = true := by native_decide

theorem mh2X2148 : Hadamard128.MH2Exists 256 2148 := checkHad0_sound2 256 2148 B2148 checkE2148

end Hadamard256.L4
