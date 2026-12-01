import CW.T.T83

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O40172

/-! Cooper–Wallis, t = 83 (Sage T_sequences_smallcases), w = 121 (turyn-type from Paley conference on PG(1,q), q = 241). -/

def eStr : String := "0-+-+-+++-+++---++-+--++-------++-+++--++++-++--++--+++---+---++++--+-+---+-+--+--+-+--+-+-++++---+++-+--+-+-----+++++++++-+-+-+-++-+-+++++----+--+--+-++++++-----+++-----+-----++-+--+---+--+--++--++---+-++--+---++-+-+-++--++++--+--+---+------"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 121 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 83) * 121) :=
  cw_turyn T83.x T83.corr T83.oh (by norm_num) ok

theorem mh : MHExists 256 40172 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O40172

end Hadamard256CW
