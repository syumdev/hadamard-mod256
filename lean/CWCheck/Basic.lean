/-!
# Core-only checker for explicit Williamson-type data (Track L6)

Imports nothing beyond Lean core, so it is precompiled to native code (`precompileModules` in the
lakefile) and `native_decide` runs it natively.  Soundness is proved in `CW.Fast`.
Data: `A[k]` is the row-major `w × w` matrix `W_k`, entries `±1` encoded as `Int`.
-/
namespace CWCheck

def parseSgn (c : Char) : Int := if c = '+' then 1 else if c = '-' then -1 else 0

def parseArr (s : String) : Array Int := (s.toList.map parseSgn).toArray

def dotAux (f : Nat → Int) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => dotAux f n (acc + f n)

/-- Entry `(i, j)` of matrix `k`. -/
def wget (A : Array (Array Int)) (w k i j : Nat) : Int := (A.getD k #[]).getD (i * w + j) 0

/-- `∑_c W_a(i,c) W_b(j,c)`. -/
def dotk (A : Array (Array Int)) (w a b i j : Nat) : Int :=
  dotAux (fun c => wget A w a i c * wget A w b j c) w 0

def pairs : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def amicCheck (A : Array (Array Int)) (w : Nat) : Bool :=
  (List.range w).all fun i => (List.range w).all fun j =>
    pairs.all fun p => dotk A w p.2 p.1 i j == dotk A w p.1 p.2 i j

def sumCheck (A : Array (Array Int)) (w : Nat) : Bool :=
  (List.range w).all fun i => (List.range w).all fun j =>
    dotk A w 0 0 i j + dotk A w 1 1 i j + dotk A w 2 2 i j + dotk A w 3 3 i j ==
      (if i = j then 4 * (w : Int) else 0)

def pmCheck (A : Array (Array Int)) (w : Nat) : Bool :=
  (List.range 4).all fun k => (List.range w).all fun i => (List.range w).all fun j =>
    wget A w k i j == 1 || wget A w k i j == -1

end CWCheck
