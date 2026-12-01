-- Exact (modulus 0) re-check of the L4 dense matrix of order 8956; data B8956 from L4/Dense/X8956.lean.
import Two.DenseSound
import L4.Dense.X8956

namespace Hadamard256.L4

theorem checkE8956 : L4Check.checkHad 0 8956 B8956 = true := by native_decide

theorem mh2X8956 : Hadamard128.MH2Exists 256 8956 := checkHad0_sound2 256 8956 B8956 checkE8956

end Hadamard256.L4
