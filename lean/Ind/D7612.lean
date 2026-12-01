-- 7612: discharge without 2026 ingredients, from the provenance track (m256/provenance, ../lean256prov/Prov).
import Prov.Repl

open Hadamard128

namespace Hadamard256.Ind

theorem mh7612 : MHExists 256 7612 := Hadamard256.Prov.mh7612

#print axioms mh7612

end Hadamard256.Ind
