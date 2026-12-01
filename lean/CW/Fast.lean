import CW.Assembly
import CWCheck

/-!
# A fast checker for explicit Williamson-type data

For four `w × w` matrices stored row-major in arrays, `amicCheck` and `sumCheck` compute the
needed inner products with an accumulating loop (`dotAux`).  `amic_of_check` and
`sum_of_check` prove that a `true` result implies exactly the hypotheses `hamic` and `hsum` of
`cw_explicit`.  This replaces deciding the `Finset.sum` statements directly, which is ~10×
slower in compiled code for large `w`.
-/

open Matrix

namespace Hadamard256CW
open Hadamard128

export CWCheck (dotAux wget dotk pairs amicCheck sumCheck pmCheck)

lemma dotAux_eq (f : ℕ → ℤ) (n : ℕ) (acc : ℤ) :
    dotAux f n acc = acc + ∑ c ∈ Finset.range n, f c := by
  induction n generalizing acc with
  | zero => simp [dotAux]
  | succ n ih => rw [dotAux, ih, Finset.sum_range_succ]; ring

lemma dotk_eq (A : Array (Array ℤ)) (w a b : ℕ) (i j : Fin w) :
    dotk A w a b i j = ∑ c : Fin w, wget A w a i c * wget A w b j c := by
  rw [dotk, dotAux_eq, zero_add,
    Fin.sum_univ_eq_sum_range (fun c => wget A w a i c * wget A w b j c) w]

theorem pm_of_check (A : Array (Array ℤ)) (w : ℕ) (h : pmCheck A w = true) :
    ∀ (k : Fin 4) (i j : Fin w), wget A w k i j = 1 ∨ wget A w k i j = -1 := by
  intro k i j
  have hk := List.all_eq_true.1 h k (List.mem_range.2 k.2)
  have hi := List.all_eq_true.1 hk i (List.mem_range.2 i.2)
  have hj := List.all_eq_true.1 hi j (List.mem_range.2 j.2)
  simpa using hj

theorem amic_of_check (A : Array (Array ℤ)) (w : ℕ) (h : amicCheck A w = true) :
    ∀ k l : Fin 4, k < l → ∀ i j : Fin w,
      ∑ c : Fin w, wget A w l i c * wget A w k j c = ∑ c : Fin w, wget A w k i c * wget A w l j c := by
  intro k l hkl i j
  have hi := List.all_eq_true.1 h i (List.mem_range.2 i.2)
  have hj := List.all_eq_true.1 hi j (List.mem_range.2 j.2)
  have hp : ∀ p ∈ pairs, dotk A w p.2 p.1 i j = dotk A w p.1 p.2 i j := by
    intro p hp; simpa using List.all_eq_true.1 hj p hp
  have key : (k.val, l.val) ∈ pairs := by
    fin_cases k <;> fin_cases l <;> simp_all [pairs] <;> omega
  have := hp _ key
  simp only at this
  rwa [dotk_eq, dotk_eq] at this

theorem sum_of_check (A : Array (Array ℤ)) (w : ℕ) (h : sumCheck A w = true) :
    ∀ i j : Fin w, ∑ k : Fin 4, ∑ c : Fin w, wget A w k i c * wget A w k j c =
      if i = j then 4 * (w : ℤ) else 0 := by
  intro i j
  have hi := List.all_eq_true.1 h i (List.mem_range.2 i.2)
  have hj := List.all_eq_true.1 hi j (List.mem_range.2 j.2)
  simp only [beq_iff_eq] at hj
  have hk : ∀ k : Fin 4, ∑ c : Fin w, wget A w k i c * wget A w k j c = dotk A w k k i j :=
    fun k => (dotk_eq A w k k i j).symm
  rw [Finset.sum_congr rfl (fun k _ => hk k), Fin.sum_univ_four]
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [e0, e1, e2, e3, hj]
  by_cases hij : i = j
  · simp [hij]
  · have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    simp [hij, this]

end Hadamard256CW
