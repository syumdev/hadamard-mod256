import CW.T.T13

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O10972

/-! Cooper–Wallis, t = 13 (Sage T_sequences_smallcases), w = 211 (turyn-type from Paley conference on PG(1,q), q = 421). -/

def eStr : String := "0+++++--+++-++++++-+---+--+-+--+-++-+-+----+--++---++-+--+-------+-+-+++-+-++--++-+++-+--+--+---++--+-+--++--++---+--+-+------+-++------+-----+-+++-++-+-+-++-+-----++-+--+--+--+-++++--++-+-+-+----++----+++--+++--++-++--+--+-++--+-++++++++--++-+----+++---++++--+-+----+++++++---+----+-+---+-+-++----+-+-+++++---+--++--++-----++--+---+++----+---++--+++++-++++++-+-+-+++----++-++--+++-+------++++-----+++-++++-+-+---+--++-+-+"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 211 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 13) * 211) :=
  cw_turyn T13.x T13.corr T13.oh (by norm_num) ok

theorem mh : MHExists 256 10972 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O10972

end Hadamard256CW
