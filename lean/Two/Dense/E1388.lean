-- Exact (modulus 0) re-check of the L4 dense matrix of order 1388; data B1388 from L4/Dense/X1388.lean.
import Two.DenseSound
import L4.Dense.X1388

namespace Hadamard256.L4

theorem checkE1388 : L4Check.checkHad 0 1388 B1388 = true := by native_decide

theorem mh2X1388 : Hadamard128.MH2Exists 256 1388 := checkHad0_sound2 256 1388 B1388 checkE1388

end Hadamard256.L4
