import CW.Assembly

set_option maxRecDepth 100000

open Matrix

namespace Hadamard256CW
open Hadamard128

namespace T47

instance : NeZero 47 := ⟨by norm_num⟩

def tStr : Array String := #["+--00-+-00000000+--00--000000000000000000000000", "000-+000---+++++000+-00+00000000000000000000000", "00000000000000000000000000-0+0000+-+++0000+0-00", "000000000000000000000000++0-0-++-00000-+--0-0-+"]
def tArr : Array (Array ℤ) := tStr.map parseArr
def x (r : Fin 4) (z : ZMod 47) : ℤ := (tArr.getD r.val #[]).getD z.val 0

theorem corr : ∀ u : ZMod 47, ∑ r : Fin 4, xcorr (x r) (x r) u =
    if u = 0 then (Fintype.card (ZMod 47) : ℤ) else 0 := by native_decide

def e0 (u v : Fin 4 × ZMod 47) : ℤ := E0 (fun r => circulant (x r)) u v
def e1 (u v : Fin 4 × ZMod 47) : ℤ := E1 (fun r => circulant (x r)) u v
def e2 (u v : Fin 4 × ZMod 47) : ℤ := E2 (fun r => circulant (x r)) u v
def e3 (u v : Fin 4 × ZMod 47) : ℤ := E3 (fun r => circulant (x r)) u v

theorem oh : ∀ u v, OneHot (e0 u v) (e1 u v) (e2 u v) (e3 u v) := by native_decide

end T47

end Hadamard256CW
