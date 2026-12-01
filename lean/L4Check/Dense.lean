import GSCheck

/-!
# Core-only checker for an explicit `±1` matrix given as hex-packed bits

Bit `k = i * n + j` (row-major) lives in hex character `k / 4`, bit `k % 4` of its value; a set bit
means entry `-1`.  `checkHad M n B` checks `(H Hᵀ) i j ≡ 0 (mod M)` for all `i < j`; the diagonal
equals `n` because every entry is `±1`.  Soundness: `Hadamard256.L4.checkHad_sound`.
-/
namespace L4Check

open GSCheck

def hexVal (c : UInt8) : Nat :=
  if c.toNat ≥ 48 && c.toNat ≤ 57 then c.toNat - 48
  else if c.toNat ≥ 97 && c.toNat ≤ 102 then c.toNat - 87 else 0

def bitAt (B : ByteArray) (k : Nat) : Bool := (hexVal (B.get! (k / 4)) >>> (k % 4)) % 2 == 1

def ent (B : ByteArray) (n i j : Nat) : Int := if bitAt B (i * n + j) then -1 else 1

def rowsOf (B : ByteArray) (n : Nat) : Array (Array Int) :=
  Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => ent B n i.val j.val

def dotR (R : Array (Array Int)) (n i j : Nat) : Int := sumTo (fun k => (R[i]!)[k]! * (R[j]!)[k]!) n

/-- `dotAux a b k acc = acc + Σ_{x < k} a[x]! * b[x]!` (tail recursive, rows passed directly). -/
def dotAux (a b : Array Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc => dotAux a b k (acc + a[k]! * b[k]!)

def dotF (R : Array (Array Int)) (n i j : Nat) : Int := dotAux (R[i]!) (R[j]!) n 0

def checkHadR (M n : Nat) (R : Array (Array Int)) : Bool :=
  allTo (fun i => allTo (fun j => j ≤ i || dotF R n i j % (M : Int) == 0) n) n

def checkHad (M n : Nat) (B : ByteArray) : Bool := checkHadR M n (rowsOf B n)

end L4Check
