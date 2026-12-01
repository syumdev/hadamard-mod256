/-!
# Core-only checker for Goethals–Seidel word certificates

This module imports nothing beyond Lean core, so it can be precompiled to native code
(`precompileModules = true` in the lakefile) and `native_decide` then evaluates `checkGSN`
natively.  The checker is an ordinary `Bool` function; its soundness
(`checkGSN M n (parseGroups D) = true → MHExists M n`) is proved in
`Hadamard256.GSCheckSound` against Lemma A (`Hadamard128.multigroup_exists`).

Data layout: `W[a][i][x]` is entry `x` of word `i ∈ {0,1,2,3}` of group `a`; group `a` is the
cyclic group `ℤ/m_a` with `m_a = W[a][0].size`.
-/
namespace GSCheck

/-- `sumAux f n acc = acc + f 0 + … + f (n-1)` (tail recursive). -/
def sumAux (f : Nat → Int) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => sumAux f n (acc + f n)

def sumTo (f : Nat → Int) (n : Nat) : Int := sumAux f n 0

def natSumAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => natSumAux f n (acc + f n)

def natSumTo (f : Nat → Nat) (n : Nat) : Nat := natSumAux f n 0

/-- `allTo p n = p 0 && … && p (n-1)`. -/
def allTo (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allTo p n

def parseSign (c : Char) : Int := if c = '+' then 1 else if c = '-' then -1 else 0

def parseWord (s : String) : Array Int := (s.toList.map parseSign).toArray

def parseGroups (L : List (List String)) : Array (Array (Array Int)) :=
  (L.map (fun ws => (ws.map parseWord).toArray)).toArray

abbrev Groups := Array (Array (Array Int))

/-- Entry `x` of word `i` of group `a`. -/
def wd (W : Groups) (a i x : Nat) : Int := ((W[a]!)[i]!)[x]!

/-- Size of group `a`. -/
def gsz (W : Groups) (a : Nat) : Nat := ((W[a]!)[0]!).size

def total (W : Groups) : Nat := natSumTo (fun a => gsz W a) W.size

def rsum (W : Groups) (a i : Nat) : Int := sumTo (fun x => wd W a i x) (gsz W a)

/-- Combined periodic autocorrelation of group `a` at shift `t`. -/
def autoc (W : Groups) (a t : Nat) : Int :=
  sumTo (fun i => sumTo (fun x => wd W a i x * wd W a i ((x + t) % gsz W a)) (gsz W a)) 4

def okShape (W : Groups) : Bool :=
  allTo (fun a => 0 < gsz W a &&
    allTo (fun i => allTo (fun x => wd W a i x == 1 || wd W a i x == -1) (gsz W a)) 4) W.size

def okP1 (M : Nat) (W : Groups) : Bool :=
  allTo (fun a => allTo (fun t => t == 0 ||
    (autoc W a t - (4 * (gsz W a : Int) - 4 * (total W : Int))) % (M : Int) == 0) (gsz W a)) W.size

def okP2 (M : Nat) (W : Groups) : Bool :=
  allTo (fun a => allTo (fun b => a == b || allTo (fun i => allTo (fun j =>
    ((rsum W a i - rsum W b i) - (rsum W a j - rsum W b j)) % (M : Int) == 0) 4) 4) W.size) W.size

def okP3 (M : Nat) (W : Groups) : Bool :=
  allTo (fun a => allTo (fun b => a == b ||
    (sumTo (fun i => rsum W a i + rsum W b i) 4
      + 4 * ((total W : Int) - (gsz W a : Int) - (gsz W b : Int))) % (M : Int) == 0) W.size) W.size

/-- Premises 1–3 of Lemma A modulo `M`, plus `4 · Σ m_a = n`. -/
def checkGSN (M n : Nat) (W : Groups) : Bool :=
  okShape W && okP1 M W && okP2 M W && okP3 M W && 4 * total W == n

end GSCheck
