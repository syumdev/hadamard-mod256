-- Exact (modulus 0) re-check of the L4 dense matrix of order 1916; data B1916 from L4/Dense/X1916.lean.
import Two.DenseSound
import L4.Dense.X1916

namespace Hadamard256.L4

theorem checkE1916 : L4Check.checkHad 0 1916 B1916 = true := by native_decide

theorem mh2X1916 : Hadamard128.MH2Exists 256 1916 := checkHad0_sound2 256 1916 B1916 checkE1916

end Hadamard256.L4
