-- 30956: discharge without 2026 ingredients, from the provenance track (m256/provenance, ../lean256prov/Prov).
import Prov.Alt

open Hadamard128

namespace Hadamard256.Ind

theorem mh30956 : MHExists 256 30956 := Hadamard256.Prov.mh30956_infl

#print axioms mh30956

end Hadamard256.Ind
