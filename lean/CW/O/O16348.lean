import CW.T.T67

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O16348

/-! Cooper–Wallis, t = 67 (Sage hadamard_matrix_cooper_wallis_smallcases db[67] (Sawade 1985 T-matrices)), w = 61 (turyn-type from Paley conference on PG(1,q), q = 121). -/

def eStr : String := "0+----+++-+-+-+---+-+-++-+-++---+++--++++++-+--+--+++--++-++++-+---++--+--+++----+-+-++--+--+--+++++------+--------+--+-++"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 61 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 67) * 61) :=
  cw_turyn T67.x T67.corr T67.oh (by norm_num) ok

theorem mh : MHExists 256 16348 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O16348

end Hadamard256CW
