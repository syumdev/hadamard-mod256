import CW.T.T47

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O21996

/-! Cooper–Wallis, t = 47 (Sage T_sequences_smallcases), w = 117 (turyn-type from Paley conference on PG(1,q), q = 233). -/

def eStr : String := "0+-----------+-+++-----+++--+--++-++++---+--++-+--+-++++--++-++-+++--+-+-+----+++-+-++-++-+---+--+---++-+--+---+-+-+++-++++++-+++----++-+++---+----+++-----+--+-+++++++--+---+++--++-+----++++--+++-++-+---++---++-++-+-++-++++-+-+-+-+-++"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 117 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 47) * 117) :=
  cw_turyn T47.x T47.corr T47.oh (by norm_num) ok

theorem mh : MHExists 256 21996 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O21996

end Hadamard256CW
