import CW.T.T17

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O10676

/-! Cooper–Wallis, t = 17 (Sage T_sequences_smallcases), w = 157 (turyn-type from Paley conference on PG(1,q), q = 313). -/

def eStr : String := "0--+++++-++++++------+----+-++-+++-+++++-++++-++-+-++++-+++++--+--+-+--++--+--+--++-+-+++-+-++-++++-+++-++----++++-+-+--+++---+--+++-++--++----+--+-++-+-----++-+-++++----+++-+--++--+++-++---+--+--++++++-+--+-++---+---+-+++-----+-----++---+++--++-----+++--+-+---+-+++++---+-+++-+-+++-+++----+-+++-+-+--+-+-+++-+-++-"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 157 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 17) * 157) :=
  cw_turyn T17.x T17.corr T17.oh (by norm_num) ok

theorem mh : MHExists 256 10676 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O10676

end Hadamard256CW
