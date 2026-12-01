-- Exact (modulus 0) re-check of the L4 dense matrix of order 3292; data B3292 from L4/Dense/X3292.lean.
import Two.DenseSound
import L4.Dense.X3292

namespace Hadamard256.L4

theorem checkE3292 : L4Check.checkHad 0 3292 B3292 = true := by native_decide

theorem mh2X3292 : Hadamard128.MH2Exists 256 3292 := checkHad0_sound2 256 3292 B3292 checkE3292

end Hadamard256.L4
