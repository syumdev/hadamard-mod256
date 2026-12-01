import CW.T.T71

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O14484

/-! Cooper–Wallis, t = 71 (Sage T_sequences_smallcases), w = 51 (turyn-type from Paley conference on PG(1,q), q = 101). -/

def eStr : String := "0++++-+-+---+++++--+--++---+++----+-+++-++-+++-+-+--++++++-+++---+----+-++-++-++--+++--+-+--+------+-+"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 51 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 71) * 51) :=
  cw_turyn T71.x T71.corr T71.oh (by norm_num) ok

theorem mh : MHExists 256 14484 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O14484

end Hadamard256CW
