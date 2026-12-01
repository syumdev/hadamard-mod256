import CW.T.T89

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O18156

/-! Cooper–Wallis, t = 89 (Sage T_sequences_smallcases), w = 51 (turyn-type from Paley conference on PG(1,q), q = 101). -/

def eStr : String := "0++++-+-+---+++++--+--++---+++----+-+++-++-+++-+-+--++++++-+++---+----+-++-++-++--+++--+-+--+------+-+"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 51 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 89) * 51) :=
  cw_turyn T89.x T89.corr T89.oh (by norm_num) ok

theorem mh : MHExists 256 18156 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O18156

end Hadamard256CW
