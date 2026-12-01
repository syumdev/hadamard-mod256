import CW.T.T53

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O10388

/-! Cooper–Wallis, t = 53 (Sage T_sequences_smallcases), w = 49 (turyn-type from Paley conference on PG(1,q), q = 97). -/

def eStr : String := "0+-+++--+++---+++++-+-++----+-+-++-+-+++-+++-++-++---+++-+++-+++++------+-++-----+-+--+--+--++-+++"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 49 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 53) * 49) :=
  cw_turyn T53.x T53.corr T53.oh (by norm_num) ok

theorem mh : MHExists 256 10388 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O10388

end Hadamard256CW
