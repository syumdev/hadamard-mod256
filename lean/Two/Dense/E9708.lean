-- Exact (modulus 0) re-check of the dense matrix of order 9708; data from Hadamard256/Dense/X9708.lean.
import Two.DenseSound
import Hadamard256.Dense.X9708

namespace Hadamard256.Dense

theorem checkE9708 : L4Check.checkHad 0 9708 B9708 = true := by native_decide

theorem mh2X9708 : Hadamard128.MH2Exists 256 9708 := L4.checkHad0_sound2 256 9708 B9708 checkE9708

end Hadamard256.Dense
