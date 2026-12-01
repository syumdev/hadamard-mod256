import CW.T.T17

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O22508

/-! Cooper–Wallis, t = 17 (Sage T_sequences_smallcases), w = 331 (turyn-type from Paley conference on PG(1,q), q = 661). -/

def eStr : String := "0--++-+++-----+-+-+++++--++-++--+---+--+-+++-+--+++-----+-------+--++-+++++++-+++-+-++-++-+---+-+-+-+---+---+++-++-+--+++-++---++-+--+++++++-+-+-+--+-++----++++-++----+------++-+-+---++++-+-++++++---++++-++++-----+++--++----++--+-++--+++++------++---+--+---++-+-++-+++-++-++-++----+-+++--++----+++--+-+++--------++-+-++++-++---+----+-+++-++---+-+++++--+-+-+-++-++++--+--+-++--++-++++-+--+++---+++-+++-----++-+++---+--++-+-+--+-+--++----++--+-++--++-++-+-++-+---+-++-++-+-+-----+-++-++++++--+-+-+++-+--+++-+--+-++----++++++++-+-+-++----++-++---+--++++---+--+---+---------+----+++-----+---+-+-+---++---+-+-+---+-+--+--++++-++++---+---++---++--+-+------+-+--+---++-"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 331 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 17) * 331) :=
  cw_turyn T17.x T17.corr T17.oh (by norm_num) ok

theorem mh : MHExists 256 22508 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O22508

end Hadamard256CW
