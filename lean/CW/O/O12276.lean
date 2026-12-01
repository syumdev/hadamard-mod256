import CW.T.T11

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O12276

/-! Cooper–Wallis, t = 11 (Sage T_sequences_smallcases), w = 279 (turyn-type from Paley conference on PG(1,q), q = 557). -/

def eStr : String := "0+-+-++++++---++----++-+-+--+-+-+++----+---+++-----++-++--++-++--+++-++++++-++-++-+-+++---++----+++++--+-++-++--+++-+-+++-+++--+--+-++-+--++---+-++-+-+---++++++----++-++++--++-+---+-++-+-+-+--+--+-+------++--+--+++-+-+---++-+++-+-+--+----+-+-+-+---+-+-+-+++-+--++--+-+-++------++--++-+-+--++++++--++----+--------+---------+-+++------+---++-++++++-++---++--+-+-+++++---++++++++----+----++--+-+++--+-++-+-+--+------++++-++--++++----+++--+---+-----+--++---++++--+-+--+-++--+--+-----+++---+-+-+++-++--+++--++---++-+-++-++-+++-+--+------++++++--+-++--+--+-+-+++++"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 279 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 11) * 279) :=
  cw_turyn T11.x T11.corr T11.oh (by norm_num) ok

theorem mh : MHExists 256 12276 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O12276

end Hadamard256CW
