import Hadamard256.Couplings
import Hadamard256.Words.W2396
import Hadamard256.Words.W3788
import Hadamard256.Words.W45548

/-!
# Negative controls for the in-Lean finite checks

Each example shows that a decision procedure used for a certificate *rejects* a corrupted or
out-of-scope variant, so the positive `native_decide` results are not vacuous.
-/

namespace Hadamard256.NegativeTests

open GSCheck

/-- Flip one sign of word 0 of group 0. -/
def flipWord (W : Groups) : Groups :=
  let g := W[0]!
  let w := g[0]!
  W.set! 0 (g.set! 0 (w.set! 5 (-w[5]!)))

/-- Flip the sign of the first nonzero entry in row 0 of a parsed matrix. -/
def flipFirst (A : Array (Array ℤ)) : Array (Array ℤ) :=
  let r := A[0]!
  match r.findIdx? (· ≠ 0) with
  | some k => A.set! 0 (r.set! k (-r[k]!))
  | none => A

-- a single sign flip in a witness word is rejected
example : checkGSN 256 2396 (flipWord (parseGroups Words.D2396)) = false := by native_decide
example : checkGSN 256 45548 (flipWord (parseGroups Words.D45548)) = false := by native_decide
-- the certificate does not certify a different order
example : checkGSN 256 2400 (parseGroups Words.D2396) = false := by native_decide
-- modulus matters: 2396's words satisfy the premises mod 256 but not mod 512
example : checkGSN 512 2396 (parseGroups Words.D2396) = false := by native_decide
-- (3788's words happen to satisfy them mod 512 as well; its witness has gcd 512)
example : checkGSN 512 3788 (parseGroups Words.D3788) = true := by native_decide

-- corrupted couplings are rejected (largest d = 2 and largest d = 1 coupling)
example : ¬ CouplingOK 122 2 (ofData 122 2 (flipFirst A148)) := by native_decide
example : ¬ CouplingOK 196 1 (ofData 196 1 (flipFirst A236)) := by native_decide
-- a coupling used with the wrong block size is rejected
example : ¬ CouplingOK 61 4 (ofData 61 4 A148) := by native_decide

end Hadamard256.NegativeTests
