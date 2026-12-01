import CW.T.T11

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O13244

/-! Cooper–Wallis, t = 11 (Sage T_sequences_smallcases), w = 301 (turyn-type from Paley conference on PG(1,q), q = 601). -/

def eStr : String := "0+----+-----++++-+++--+--++-+--+-+--+--+-++++++-+---+----+--++--+--++-+-++++++++--+---+---++++--+++-+++---++----+++-+++-----+-++++-++-+++++--+--+-++++-----++-+---+++--++++++-++++-++-+-++---+---------+++--+--+++-+--+++--+++-++-++-+--++---++-+-+----++-+-++-+-----+--+++-+-+----++-++++++++++--++++++-+++++-+-+++-+-+--++-+-+-+-+---++-+------+--+++-+-++++-----++-+------++-++--++++---+++-++--+--++++-++---++-++-+-+-+-+++-++-----+++-+---+-+-++--+--+----++-+-++-+----+++--+-+---+++-+----+-+--+---+--+-++--+--+---+--++-+--+---+---++-+-+-+-----++---++--+++-+---+----+-+-++++---+++++----++---++-+++-+--+-+---+-++"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 301 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 11) * 301) :=
  cw_turyn T11.x T11.corr T11.oh (by norm_num) ok

theorem mh : MHExists 256 13244 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O13244

end Hadamard256CW
