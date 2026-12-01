import CW.T.T17

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O15572

/-! Cooper–Wallis, t = 17 (Sage T_sequences_smallcases), w = 229 (turyn-type from Paley conference on PG(1,q), q = 457). -/

def eStr : String := "0-+-+-++--++-+----++-+-++--+--+-+---+--+-+--+---++-+--+----+--+-+--+++---++--++--+--+++-++-+++-++++-++++--++++++++++-+-+-+--+---+-+-+++---++++++----++++-++++++-----++-+-++++-++++---+---++-++-++----++--+-+-++-++++--+++-+-+++-+-++++-+-----+-----+--++-+---++++++--++-+--+++---++-+++-++-+---+-+++++--+-+--+-+-+++-+--+-++-+-+--+--+------+---++++++++-+-+-+-+--++-+---+-+++-+++---+--+++--++--++-++-++-----+++-+---++++--+---+++++---+-----+++--+++++--+-++++--++------"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 229 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 17) * 229) :=
  cw_turyn T17.x T17.corr T17.oh (by norm_num) ok

theorem mh : MHExists 256 15572 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O15572

end Hadamard256CW
