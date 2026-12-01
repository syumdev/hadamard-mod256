import Hadamard256Infl.R6Final
import Hadamard256Infl.R6Rank2
import Hadamard256Infl.CPAll
import Hadamard256Infl.Chains
import Hadamard256Infl.Chain21436
import Hadamard256Infl.R2All
import Hadamard256Infl.ConfAll
import Hadamard256Infl.Conf.C4348
import Hadamard256Infl.CxAll

open Hadamard128

namespace Hadamard256

/-- The 54 inflation / bordered / realification base witnesses of the M256 ledger. -/
def inflOrders : List ℕ := [2876, 3004, 4076, 4348, 5308, 5884, 6332, 6652, 7148, 7388, 7628, 7916, 8156, 8380, 8396, 8684, 10172, 10236, 10748, 11452, 11516, 12476, 12524, 12532, 12988, 13556, 14284, 14316, 14572, 16316, 16876, 17132, 17612, 18412, 19148, 20428, 20972, 21436, 23276, 24812, 27116, 27628, 29164, 29420, 32236, 32748, 33004, 33260, 36076, 37612, 37868, 43244, 43756, 44012]

theorem inflOrders_length : inflOrders.length = 54 := rfl

/-- **Every one of the 54 orders is `MH_256`** (no hypotheses). -/
theorem infl54 : ∀ n ∈ inflOrders, MHExists 256 n :=
  List.forall_mem_cons.mpr ⟨mh2876, List.forall_mem_cons.mpr ⟨mh3004, List.forall_mem_cons.mpr ⟨mh4076, List.forall_mem_cons.mpr ⟨mh4348, List.forall_mem_cons.mpr ⟨mh5308, List.forall_mem_cons.mpr ⟨mh5884, List.forall_mem_cons.mpr ⟨mh6332, List.forall_mem_cons.mpr ⟨mh6652, List.forall_mem_cons.mpr ⟨mh7148, List.forall_mem_cons.mpr ⟨mh7388, List.forall_mem_cons.mpr ⟨mh7628, List.forall_mem_cons.mpr ⟨mh7916, List.forall_mem_cons.mpr ⟨mh8156, List.forall_mem_cons.mpr ⟨mh8380, List.forall_mem_cons.mpr ⟨mh8396, List.forall_mem_cons.mpr ⟨mh8684, List.forall_mem_cons.mpr ⟨mh10172, List.forall_mem_cons.mpr ⟨mh10236, List.forall_mem_cons.mpr ⟨mh10748, List.forall_mem_cons.mpr ⟨mh11452, List.forall_mem_cons.mpr ⟨mh11516, List.forall_mem_cons.mpr ⟨mh12476, List.forall_mem_cons.mpr ⟨mh12524, List.forall_mem_cons.mpr ⟨mh12532, List.forall_mem_cons.mpr ⟨mh12988, List.forall_mem_cons.mpr ⟨mh13556, List.forall_mem_cons.mpr ⟨mh14284, List.forall_mem_cons.mpr ⟨mh14316, List.forall_mem_cons.mpr ⟨mh14572, List.forall_mem_cons.mpr ⟨mh16316, List.forall_mem_cons.mpr ⟨mh16876, List.forall_mem_cons.mpr ⟨mh17132, List.forall_mem_cons.mpr ⟨mh17612, List.forall_mem_cons.mpr ⟨mh18412, List.forall_mem_cons.mpr ⟨mh19148, List.forall_mem_cons.mpr ⟨mh20428, List.forall_mem_cons.mpr ⟨mh20972, List.forall_mem_cons.mpr ⟨mh21436, List.forall_mem_cons.mpr ⟨mh23276, List.forall_mem_cons.mpr ⟨mh24812, List.forall_mem_cons.mpr ⟨mh27116, List.forall_mem_cons.mpr ⟨mh27628, List.forall_mem_cons.mpr ⟨mh29164, List.forall_mem_cons.mpr ⟨mh29420, List.forall_mem_cons.mpr ⟨mh32236, List.forall_mem_cons.mpr ⟨mh32748, List.forall_mem_cons.mpr ⟨mh33004, List.forall_mem_cons.mpr ⟨mh33260, List.forall_mem_cons.mpr ⟨mh36076, List.forall_mem_cons.mpr ⟨mh37612, List.forall_mem_cons.mpr ⟨mh37868, List.forall_mem_cons.mpr ⟨mh43244, List.forall_mem_cons.mpr ⟨mh43756, List.forall_mem_cons.mpr ⟨mh44012, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Hadamard256
