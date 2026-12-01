import CW.T.T19

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O13756

/-! Cooper–Wallis, t = 19 (Sage T_sequences_smallcases), w = 181 (turyn-type from Paley conference on PG(1,q), q = 361). -/

def eStr : String := "0++-+-++----+--+-+---+-++----+++-----+--+-+-+-+-++-+++-+-+---++++--++----+-+--+-+--++------+++++--+-------+++-++---++-++-++-++----++--++---+-+++++------++---+-----+++-+-+-+-+++--++-+++--++-+++++++++-++-+-+++-++--+-+-++-+-++++-++--++--+-++---+++---++-++---+--+-+-+---++-+-++-+-+--++-----+++++-+--++--+-++-++++++-+++----------+++-+-++-++-+--++++-+++++---+-++-----+"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 181 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 19) * 181) :=
  cw_turyn T19.x T19.corr T19.oh (by norm_num) ok

theorem mh : MHExists 256 13756 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O13756

end Hadamard256CW
