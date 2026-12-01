-- 36844: discharge without 2026 ingredients, from the provenance track (m256/provenance, ../lean256prov/Prov).
import Prov.Repl

open Hadamard128

namespace Hadamard256.Ind

theorem mh36844 : MHExists 256 36844 := Hadamard256.Prov.mh36844

#print axioms mh36844

end Hadamard256.Ind
