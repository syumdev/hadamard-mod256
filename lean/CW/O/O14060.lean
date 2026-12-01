import CW.T.T95

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O14060

/-! Cooper–Wallis, t = 95 (Sage T_sequences_smallcases), w = 37 (turyn-type from Paley conference on PG(1,q), q = 73). -/

def eStr : String := "0+--++++-++++++++---+-++++-++--+--+-++----+++--+++-+----+--+-+-+-+++-+--++"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 37 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 95) * 37) :=
  cw_turyn T95.x T95.corr T95.oh (by norm_num) ok

theorem mh : MHExists 256 14060 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O14060

end Hadamard256CW
