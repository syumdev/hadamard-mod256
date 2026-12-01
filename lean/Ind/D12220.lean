-- 12220: discharge without 2026 ingredients, from the provenance track (m256/provenance, ../lean256prov/Prov).
import Prov.Repl

open Hadamard128

namespace Hadamard256.Ind

theorem mh12220 : MHExists 256 12220 := Hadamard256.Prov.mh12220

#print axioms mh12220

end Hadamard256.Ind
