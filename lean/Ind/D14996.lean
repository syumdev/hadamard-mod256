-- 14996: discharge without 2026 ingredients, from the provenance track (m256/provenance, ../lean256prov/Prov).
import Prov.Repl

open Hadamard128

namespace Hadamard256.Ind

theorem mh14996 : MHExists 256 14996 := Hadamard256.Prov.mh14996

#print axioms mh14996

end Hadamard256.Ind
