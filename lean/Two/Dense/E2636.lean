-- Exact (modulus 0) re-check of the L4 dense matrix of order 2636; data B2636 from L4/Dense/X2636.lean.
import Two.DenseSound
import L4.Dense.X2636

namespace Hadamard256.L4

theorem checkE2636 : L4Check.checkHad 0 2636 B2636 = true := by native_decide

theorem mh2X2636 : Hadamard128.MH2Exists 256 2636 := checkHad0_sound2 256 2636 B2636 checkE2636

end Hadamard256.L4
