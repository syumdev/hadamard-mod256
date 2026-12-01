import Hadamard256.Ledger
import Hadamard128.Composition

/-!
# The 32 couplings (finite certificates)

`CouplingOK` is a decidable restatement of `IsCoupling` (skewness, exact `P Pᵀ = (b-1) I`, zero
diagonal blocks, signed-permutation off-diagonal blocks); `CouplingOK.isCoupling` proves it implies
`IsCoupling`.  The matrices come from `m256/reports/couplings.json` (25 exported by the kit, 7 built
from exact skew Hadamard matrices); `couplings_ok` re-checks them with `native_decide`.
-/

open Matrix

namespace Hadamard256

open Hadamard128

def parseSign (c : Char) : ℤ := if c = '+' then 1 else if c = '-' then -1 else 0

def toArr (s : String) : Array ℤ := (s.toList.map parseSign).toArray

def toRows (L : List String) : Array (Array ℤ) := (L.map toArr).toArray

/-- A `bd × bd` matrix from parsed rows, block-major: row `i*d + c` is block row `i`, offset `c`. -/
def ofData (b d : ℕ) (A : Array (Array ℤ)) : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ :=
  fun x y => (A[x.1.val * d + x.2.val]!)[y.1.val * d + y.2.val]!

/-- Decidable form of `IsCoupling`. -/
def CouplingOK (b d : ℕ) (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) : Prop :=
  Pᵀ = -P ∧ P * Pᵀ = ((b : ℤ) - 1) • (1 : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) ∧
    (∀ i c c', P ⟨i, c⟩ ⟨i, c'⟩ = 0) ∧
    (∀ i j, i ≠ j → ∀ c, ∃ c', (P ⟨i, c⟩ ⟨j, c'⟩ = 1 ∨ P ⟨i, c⟩ ⟨j, c'⟩ = -1) ∧
      ∀ c'', c'' ≠ c' → P ⟨i, c⟩ ⟨j, c''⟩ = 0)

instance (b d : ℕ) (P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ) :
    Decidable (CouplingOK b d P) := by unfold CouplingOK; infer_instance

theorem CouplingOK.isCoupling {b d : ℕ} {P : Matrix (Σ _ : Fin b, Fin d) (Σ _ : Fin b, Fin d) ℤ}
    (h : CouplingOK b d P) : IsCoupling b d P := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun i j hij c => ?_⟩
  obtain ⟨c', hs, hz⟩ := h4 i j hij c
  refine ⟨c', P ⟨i, c⟩ ⟨j, c'⟩, hs, fun c'' => ?_⟩
  by_cases e : c'' = c'
  · subst e; simp
  · rw [if_neg e]; exact hz c'' e

def A4 : Array (Array ℤ) := toRows Data.P4
def A12 : Array (Array ℤ) := toRows Data.P12
def A20 : Array (Array ℤ) := toRows Data.P20
def A28 : Array (Array ℤ) := toRows Data.P28
def A36 : Array (Array ℤ) := toRows Data.P36
def A44 : Array (Array ℤ) := toRows Data.P44
def A52 : Array (Array ℤ) := toRows Data.P52
def A60 : Array (Array ℤ) := toRows Data.P60
def A68 : Array (Array ℤ) := toRows Data.P68
def A76 : Array (Array ℤ) := toRows Data.P76
def A84 : Array (Array ℤ) := toRows Data.P84
def A92 : Array (Array ℤ) := toRows Data.P92
def A100 : Array (Array ℤ) := toRows Data.P100
def A108 : Array (Array ℤ) := toRows Data.P108
def A116 : Array (Array ℤ) := toRows Data.P116
def A124 : Array (Array ℤ) := toRows Data.P124
def A132 : Array (Array ℤ) := toRows Data.P132
def A140 : Array (Array ℤ) := toRows Data.P140
def A148 : Array (Array ℤ) := toRows Data.P148
def A156 : Array (Array ℤ) := toRows Data.P156
def A164 : Array (Array ℤ) := toRows Data.P164
def A172 : Array (Array ℤ) := toRows Data.P172
def A180 : Array (Array ℤ) := toRows Data.P180
def A188 : Array (Array ℤ) := toRows Data.P188
def A196 : Array (Array ℤ) := toRows Data.P196
def A204 : Array (Array ℤ) := toRows Data.P204
def A212 : Array (Array ℤ) := toRows Data.P212
def A220 : Array (Array ℤ) := toRows Data.P220
def A228 : Array (Array ℤ) := toRows Data.P228
def A236 : Array (Array ℤ) := toRows Data.P236
def A244 : Array (Array ℤ) := toRows Data.P244
def A252 : Array (Array ℤ) := toRows Data.P252

def couplingData (a : ℕ) : Array (Array ℤ) :=
  match a with
  | 4 => A4 | 12 => A12 | 20 => A20 | 28 => A28 | 36 => A36 | 44 => A44 | 52 => A52 | 60 => A60
  | 68 => A68 | 76 => A76 | 84 => A84 | 92 => A92 | 100 => A100 | 108 => A108 | 116 => A116
  | 124 => A124 | 132 => A132 | 140 => A140 | 148 => A148 | 156 => A156 | 164 => A164
  | 172 => A172 | 180 => A180 | 188 => A188 | 196 => A196 | 204 => A204 | 212 => A212
  | 220 => A220 | 228 => A228 | 236 => A236 | 244 => A244 | 252 => A252
  | _ => #[]

theorem couplings_ok : ∀ a < 256, a % 8 = 4 →
    CouplingOK (rowB a) (rowD a) (ofData (rowB a) (rowD a) (couplingData a)) := by
  native_decide

/-- A coupling for every residue `a ≡ 4 (mod 8)` below 256. -/
theorem coupling_exists : ∀ a < 256, a % 8 = 4 →
    ∃ P : Matrix (Σ _ : Fin (rowB a), Fin (rowD a)) (Σ _ : Fin (rowB a), Fin (rowD a)) ℤ,
      IsCoupling (rowB a) (rowD a) P :=
  fun a ha h8 => ⟨_, (couplings_ok a ha h8).isCoupling⟩

end Hadamard256
