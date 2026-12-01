import Hadamard256.Dense.X6108

/-! Negative control for the dense certificates: flipping the single entry (0,0) of the
order-6108 matrix (lowest bit of the first hex character) is rejected by `checkHad`. -/

namespace Hadamard256.Dense

/-- Flip the lowest bit of hex character 0, i.e. exactly entry (0,0). -/
def flipEntry00 (B : ByteArray) : ByteArray :=
  let c := B.get! 0
  let v : UInt8 := if c ≤ 57 then c - 48 else c - 87
  let w : UInt8 := v ^^^ 1
  B.set! 0 (if w ≤ 9 then w + 48 else w + 87)

def B6108bad : ByteArray := flipEntry00 B6108

/-- The corrupted data differs from the certificate in exactly one byte. -/
theorem B6108bad_one_byte : B6108bad.size = B6108.size ∧ B6108bad.get! 0 ≠ B6108.get! 0 ∧
    (List.range (B6108.size - 1)).all (fun k => B6108bad.get! (k + 1) == B6108.get! (k + 1)) := by
  native_decide

theorem neg_dense6108 : L4Check.checkHad 256 6108 B6108bad = false := by native_decide

end Hadamard256.Dense
