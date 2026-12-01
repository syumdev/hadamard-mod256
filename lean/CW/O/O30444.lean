import CW.T.T59

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O30444

/-! Cooper–Wallis, t = 59 (Sage T_sequences_smallcases), w = 129 (turyn-type from Paley conference on PG(1,q), q = 257). -/

def eStr : String := "0--+---+++---++-+-++-+++-----+-+++-++-+--------+--++++-+++-+-+-++--+++--+-+--++++---++----+-+++-+++++---+++-++-+-+--++++-+-+--++-+++--++++++-+--++++++---+--+--+-+---+----+-++--+--+-++-----++-++--+++++++-+++-+--+++-+-+-+----+++-++++-+-++-+++-----++-++-++-+++-"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 129 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 59) * 129) :=
  cw_turyn T59.x T59.corr T59.oh (by norm_num) ok

theorem mh : MHExists 256 30444 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O30444

end Hadamard256CW
