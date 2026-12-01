import Hadamard256Infl.RankFour

namespace Hadamard256

def inflParseSign (c : Char) : ℤ := if c = '+' then 1 else if c = '-' then -1 else 0
def inflToArr (s : String) : Array ℤ := (s.toList.map inflParseSign).toArray

end Hadamard256
