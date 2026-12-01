import L4.Dense.X1388

/-! Negative control for the explicit-matrix checker: flipping entry (0,0) of the order-1388
matrix (lowest bit of the first hex character) is rejected. -/
namespace Hadamard256.L4

def B1388bad : ByteArray := B1388.set! 0 (if B1388.get! 0 == 48 then 49 else 48)

theorem neg_dense1388 : L4Check.checkHad 256 1388 B1388bad = false := by native_decide

end Hadamard256.L4
