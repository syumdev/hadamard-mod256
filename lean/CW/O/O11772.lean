import CW.T.T9

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O11772

/-! Cooper–Wallis, t = 9 (Sage T_sequences_smallcases), w = 327 (turyn-type from Paley conference on PG(1,q), q = 653). -/

def eStr : String := "0+--+---+-+++--++-+---+++--+---++-------++-+++++--+--++++--++++-+-+---++-++--++----+++----+---------+---+--+---+----+++----+--+----+-++---+++++-+-+-++-------++++-++--+---+--+-++++-+++++++++-+-----+-++--+--+-+++-+--++++---+-+-++-+--++-+-+++--+---++-+-++-+---++++---+-+-----+-+--+-++---+-+-++++++++-----++--+-----+++-+--++--++--+---++--++--++++-++-+-+++--++-+-++-+-+-+------+--++++-----+-+-----+--+-++-++++-----++-+++--+-----++----++++++-++-+--++++-++++---++----+-+----+-+-+-+---+-++++---+---++---+-++-+-+-++-------+-+--+--++++-+---+++-+--+--+-+++-+++---+---+-+-+-+---+-++-++-+--++--+++--+------+-++--+-++---++-+-+++--+-+-+--++-+++--+--+----++--+----+---++"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 327 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 9) * 327) :=
  cw_turyn T9.x T9.corr T9.oh (by norm_num) ok

theorem mh : MHExists 256 11772 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O11772

end Hadamard256CW
