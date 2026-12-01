import CW.T.T59

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O18644

/-! Cooper–Wallis, t = 59 (Sage T_sequences_smallcases), w = 79 (turyn-type from Paley conference on PG(1,q), q = 157). -/

def eStr : String := "0++-+++--++-----++-+--+--++++-++-+-+++-++-+------++-++-+--+-+-+-+-+++-+-----++--++--+-+----+----------++++---++-+-+----+++-+++++---+-++---++++--+-+--++--+---+"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 79 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 59) * 79) :=
  cw_turyn T59.x T59.corr T59.oh (by norm_num) ok

theorem mh : MHExists 256 18644 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O18644

end Hadamard256CW
