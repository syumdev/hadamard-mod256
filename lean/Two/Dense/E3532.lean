-- Exact (modulus 0) re-check of the L4 dense matrix of order 3532; data B3532 from L4/Dense/X3532.lean.
import Two.DenseSound
import L4.Dense.X3532

namespace Hadamard256.L4

theorem checkE3532 : L4Check.checkHad 0 3532 B3532 = true := by native_decide

theorem mh2X3532 : Hadamard128.MH2Exists 256 3532 := checkHad0_sound2 256 3532 B3532 checkE3532

end Hadamard256.L4
