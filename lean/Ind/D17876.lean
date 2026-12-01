-- 17876: discharge without 2026 ingredients, from the provenance track (m256/provenance, ../lean256prov/Prov).
import Prov.Repl

open Hadamard128

namespace Hadamard256.Ind

theorem mh17876 : MHExists 256 17876 := Hadamard256.Prov.mh17876

#print axioms mh17876

end Hadamard256.Ind
