import CW.T.T93

set_option maxRecDepth 100000

namespace Hadamard256CW
open Hadamard128

namespace O15252

/-! Cooper–Wallis, t = 93 (Sage T_sequences_smallcases), w = 41 (turyn-type from Paley conference on PG(1,q), q = 81). -/

def eStr : String := "0++----+++--++-++++++-+-----+-+--++------++-+-+--++-----+-+----+-+-+++--++-++-+--+"
def eArr : Array ℤ := parseArr eStr
def e (k : ℕ) : ℤ := eArr.getD k 0

theorem ok : TurynOK 41 e := by native_decide

theorem had : HadamardExists (4 * Fintype.card (ZMod 93) * 41) :=
  cw_turyn T93.x T93.corr T93.oh (by norm_num) ok

theorem mh : MHExists 256 15252 := by
  have h := had.mh 256
  rwa [ZMod.card] at h

end O15252

end Hadamard256CW
