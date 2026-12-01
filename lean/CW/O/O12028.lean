import CW.T.T31

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O12028

/-! Cooper–Wallis, t = 31 (Sage T_sequences_smallcases), w = 97 (turyn-type from Paley conference on PG(1,q), q = 193). -/

def eStr : String := "0+-++--++++++-++---++++-------+-++++--++++++-+++++-++-+-+++-++-+++-++-+---+--+-++------++---+++-++---+--+--++-+-+--++++---+----+++-+++---+-----+++-+-+++-+-+--++-+----+-+-+--+-++-++---+-+-++--+++"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 97 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 31) * 97) :=
  cw_turyn T31.x T31.corr T31.oh (by norm_num) ok

theorem mh : MHExists 256 12028 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O12028

end Hadamard256CW
