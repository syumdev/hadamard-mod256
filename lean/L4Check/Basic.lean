import GSCheck

/-!
# Core-only checkers for Track L4 certificates

Words live on `ZMod t × ZMod s` (`t = 1` is the cyclic case), flattened with index `j1 * s + j2`.
`corrAt W t s u1 u2` is the combined periodic autocorrelation `Σ_i Σ_z w_i(z) w_i(z + u)`.
Soundness: `Hadamard256.L4.checkAbel_sound` (plain GS) and `checkBord_sound` (four-row border).
-/
namespace L4Check

open GSCheck

abbrev Words := Array (Array Int)

def wd (W : Words) (i x : Nat) : Int := (W[i]!)[x]!

def corrAt (W : Words) (t s u1 u2 : Nat) : Int :=
  sumTo (fun i => sumTo (fun z1 => sumTo (fun z2 =>
    wd W i (z1 * s + z2) * wd W i (((u1 + z1) % t) * s + (u2 + z2) % s)) s) t) 4

def rsum (W : Words) (t s i : Nat) : Int :=
  sumTo (fun z1 => sumTo (fun z2 => wd W i (z1 * s + z2)) s) t

def okWords (W : Words) (t s : Nat) : Bool :=
  W.size == 4 && 0 < t && 0 < s &&
  allTo (fun i => (W[i]!).size == t * s &&
    allTo (fun x => wd W i x == 1 || wd W i x == -1) (t * s)) 4

/-- Every nonzero shift has combined autocorrelation `≡ c (mod 256)`. -/
def okCorr (W : Words) (t s : Nat) (c : Int) : Bool :=
  allTo (fun u1 => allTo (fun u2 => (u1 == 0 && u2 == 0) ||
    (corrAt W t s u1 u2 - c) % 256 == 0) s) t

/-- Plain GS certificate of order `n = 4 t s`, combined autocorrelation `≡ 0`. -/
def checkAbel (n t s : Nat) (W : Words) : Bool :=
  okWords W t s && 4 * (t * s) == n && okCorr W t s 0

/-- Four-row bordered GS certificate of order `n = 4 + 4 t s`: autocorrelation `≡ -4` and
word sums `≡ (2, 0, 0, 0)`. -/
def checkBord (n t s : Nat) (W : Words) : Bool :=
  okWords W t s && 4 + 4 * (t * s) == n && okCorr W t s (-4) &&
  allTo (fun i => (rsum W t s i - (if i == 0 then 2 else 0)) % 256 == 0) 4

def parseWords (L : List String) : Words := (L.map parseWord).toArray

end L4Check
