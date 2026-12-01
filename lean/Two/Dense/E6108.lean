-- Exact (modulus 0) re-check of the dense matrix of order 6108; data from Hadamard256/Dense/X6108.lean.
import Two.DenseSound
import Hadamard256.Dense.X6108

namespace Hadamard256.Dense

theorem checkE6108 : L4Check.checkHad 0 6108 B6108 = true := by native_decide

theorem mh2X6108 : Hadamard128.MH2Exists 256 6108 := L4.checkHad0_sound2 256 6108 B6108 checkE6108

end Hadamard256.Dense
