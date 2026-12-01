-- 9708: discharge without 2026 ingredients, from the provenance track (m256/provenance, ../lean256prov/Prov).
import Prov.Repl

open Hadamard128

namespace Hadamard256.Ind

theorem mh9708 : MHExists 256 9708 := Hadamard256.Prov.mh9708

#print axioms mh9708

end Hadamard256.Ind
