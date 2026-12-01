-- 13516: discharge without 2026 ingredients, from the provenance track (m256/provenance, ../lean256prov/Prov).
import Prov.Alt

open Hadamard128

namespace Hadamard256.Ind

theorem mh13516 : MHExists 256 13516 := Hadamard256.Prov.mh13516_infl

#print axioms mh13516

end Hadamard256.Ind
