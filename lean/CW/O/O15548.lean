import CW.T.T23

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O15548

/-! Cooper–Wallis, t = 23 (Sage T_sequences_smallcases), w = 169 (turyn-type from Paley conference on PG(1,q), q = 337). -/

def eStr : String := "0+--+++-++-++-++-++--+---+++-+--+--++-+-++-+----+++----+++++++--+++-+--++++++-++++-+-------+++-++--+-+++-+++++-+--+-+++-++---++++++++++-++----+----++-+++-+-+-++--+++++-++---+-+--++-------+---++-+---+-++---+-+-+-+-++-++---+----++++-+-+++-++++--+++-++-+-+-++++-+---+-+-++----+--++-+-+-++-+--+--+-++++-----++---++++-++-+++--+++---+++---+--++"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 169 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 23) * 169) :=
  cw_turyn T23.x T23.corr T23.oh (by norm_num) ok

theorem mh : MHExists 256 15548 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O15548

end Hadamard256CW
