import Hadamard128.Induction
import Hadamard256.Data

/-!
# The M256 residue ledger (finite arithmetic, kernel `decide`)

`Data.table` is `induction_ledger.csv` as rows `(a, b, d, h)`; the threshold is `T = b(a-d)`.
Everything here is checked by the kernel (`decide +kernel`), not by `native_decide`.
-/

namespace Hadamard256

open Hadamard128

def rowOf (a : ℕ) : ℕ × ℕ × ℕ :=
  ((Data.table.find? (fun r => r.1 = a)).map (fun r => r.2)).getD (0, 0, 0)

def rowB (a : ℕ) : ℕ := (rowOf a).1
def rowD (a : ℕ) : ℕ := (rowOf a).2.1
def rowH (a : ℕ) : ℕ := (rowOf a).2.2

/-- The base orders `a + 256 j`, `j < h_a`. -/
def baseOrders256 : List ℕ :=
  Data.table.flatMap (fun r => (List.range r.2.2.2).map (fun j => r.1 + 256 * j))

/-- The 32 residues are exactly `{4, 12, …, 252}`. -/
theorem table_residues : Data.table.map (·.1) = (List.range 32).map (fun k => 8 * k + 4) := by
  decide +kernel

/-- Per-row arithmetic: `d ∈ {1,2}`, `d ≤ a`, `T = b(a-d) = a + 256 h`, `1 ≤ h ≤ b`. -/
theorem ledger_arith : ∀ a < 256, a % 8 = 4 →
    (rowD a = 1 ∨ rowD a = 2) ∧ rowD a ≤ a ∧ rowB a * (a - rowD a) = a + 256 * rowH a ∧
      1 ≤ rowH a ∧ rowH a ≤ rowB a := by
  intro a ha h8
  interval_cases a <;> first | omega | decide +kernel

/-- Every row has a residue `a < 256` with `a ≡ 4 (mod 8)`, distinct residues, and `rowOf` finds it. -/
theorem table_rows : ∀ r ∈ Data.table, r.1 < 256 ∧ r.1 % 8 = 4 ∧ rowOf r.1 = r.2 := by decide +kernel

theorem table_pairwise : Data.table.Pairwise (fun r s => r.1 ≠ s.1) := by decide +kernel

theorem table_has : ∀ a < 256, a % 8 = 4 → (a, rowOf a) ∈ Data.table := by
  intro a ha h8
  interval_cases a <;> first | omega | decide +kernel

/-- Membership in the base set, characterized arithmetically. -/
theorem mem_base_iff (n : ℕ) : n ∈ baseOrders256 ↔ n % 256 % 8 = 4 ∧ n / 256 < rowH (n % 256) := by
  constructor
  · intro hn
    simp only [baseOrders256, List.mem_flatMap, List.mem_map, List.mem_range] at hn
    obtain ⟨r, hr, j, hj, rfl⟩ := hn
    obtain ⟨h1, h2, h3⟩ := table_rows r hr
    have e1 : (r.1 + 256 * j) % 256 = r.1 := by omega
    have e2 : (r.1 + 256 * j) / 256 = j := by omega
    rw [e1, e2, rowH, h3]
    exact ⟨h2, hj⟩
  · rintro ⟨h8, hj⟩
    have hr := table_has (n % 256) (Nat.mod_lt _ (by norm_num)) h8
    simp only [baseOrders256, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, hr, n / 256, hj, by omega⟩

theorem baseOrders_mem : ∀ a < 256, a % 8 = 4 → ∀ j < rowH a, a + 256 * j ∈ baseOrders256 := by
  intro a ha h8 j hj
  rw [mem_base_iff]
  have e1 : (a + 256 * j) % 256 = a := by omega
  have e2 : (a + 256 * j) / 256 = j := by omega
  rw [e1, e2]
  exact ⟨h8, hj⟩

theorem baseOrders_length : baseOrders256.length = 1003 := by decide +kernel

theorem baseOrders_nodup : baseOrders256.Nodup := by
  rw [baseOrders256, List.nodup_flatMap]
  refine ⟨fun r _ => List.nodup_range.map (fun j j' h => by simpa using h), ?_⟩
  refine table_pairwise.imp_of_mem (fun {r s} hr hs hne => ?_)
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro x hx hx'
  simp only [List.mem_map, List.mem_range] at hx hx'
  obtain ⟨j, -, rfl⟩ := hx
  obtain ⟨j', -, e⟩ := hx'
  have h1 := (table_rows r hr).1
  have h2 := (table_rows s hs).1
  exact hne (by omega)

theorem baseOrders_max : (∀ n ∈ baseOrders256, n ≤ 45804) ∧ 45804 ∈ baseOrders256 := by
  refine ⟨fun n hn => ?_, by rw [mem_base_iff]; decide +kernel⟩
  rw [mem_base_iff] at hn
  have := (table_rows _ (table_has (n % 256) (Nat.mod_lt _ (by norm_num)) hn.1)).1
  have hmax : ∀ a < 256, a % 8 = 4 → a + 256 * (rowH a - 1) ≤ 45804 := by
    intro a ha h8; interval_cases a <;> first | omega | decide +kernel
  have := hmax (n % 256) (Nat.mod_lt _ (by norm_num)) hn.1
  omega

/-! ### The classification of `base_certificate_index.csv` is a partition of the base set

`Data.tagged` lists all 1003 indexed orders in increasing order with a class tag; the three class
lists are its tag-filtered projections.  All checks below are linear-size kernel computations. -/

theorem tagged_chain : (Data.tagged.map (·.1)).IsChain (· < ·) := by decide +kernel
theorem tagged_length : Data.tagged.length = 1003 := by decide +kernel
theorem tagged_tags : ∀ p ∈ Data.tagged, p.2 < 3 := by decide +kernel
theorem tagged_base : ∀ p ∈ Data.tagged, p.1 % 256 % 8 = 4 ∧ p.1 / 256 < rowH (p.1 % 256) := by
  decide +kernel
theorem classical_eq : Data.classical = (Data.tagged.filter (fun p => p.2 = 0)).map (·.1) := by
  decide +kernel
theorem initial_eq : Data.initialModular = (Data.tagged.filter (fun p => p.2 = 1)).map (·.1) := by
  decide +kernel
theorem later_eq : Data.laterModular = (Data.tagged.filter (fun p => p.2 = 2)).map (·.1) := by
  decide +kernel

theorem classes_length :
    Data.classical.length = 852 ∧ Data.initialModular.length = 24 ∧ Data.laterModular.length = 127 := by
  decide +kernel

lemma tagged_nodup : (Data.tagged.map (·.1)).Nodup := by
  exact (List.isChain_iff_pairwise.mp tagged_chain).imp (fun h => ne_of_lt h)

lemma tagged_sub_base : ∀ n ∈ Data.tagged.map (·.1), n ∈ baseOrders256 := by
  intro n hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  exact (mem_base_iff _).mpr (tagged_base p hp)

lemma base_sub_tagged : ∀ n ∈ baseOrders256, n ∈ Data.tagged.map (·.1) := by
  have hsub : (Data.tagged.map (·.1)).toFinset ⊆ baseOrders256.toFinset := by
    intro n hn; simp only [List.mem_toFinset] at hn ⊢; exact tagged_sub_base n hn
  have hcard : baseOrders256.toFinset.card ≤ (Data.tagged.map (·.1)).toFinset.card := by
    rw [List.toFinset_card_of_nodup baseOrders_nodup, List.toFinset_card_of_nodup tagged_nodup,
      List.length_map, baseOrders_length, tagged_length]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro n hn
  have : n ∈ baseOrders256.toFinset := List.mem_toFinset.mpr hn
  rw [← heq, List.mem_toFinset] at this
  exact this

/-- The three classes cover the base set ... -/
theorem classes_cover : ∀ n ∈ baseOrders256,
    n ∈ Data.classical ∨ n ∈ Data.initialModular ∨ n ∈ Data.laterModular := by
  intro n hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (base_sub_tagged n hn)
  rw [classical_eq, initial_eq, later_eq]
  have ht := tagged_tags p hp
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  rcases (by omega : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2) with h | h | h
  · exact Or.inl ⟨p, ⟨hp, h⟩, rfl⟩
  · exact Or.inr (Or.inl ⟨p, ⟨hp, h⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, ⟨hp, h⟩, rfl⟩)

/-- ... are contained in it ... -/
theorem classes_sub : ∀ n ∈ Data.classical ++ Data.initialModular ++ Data.laterModular,
    n ∈ baseOrders256 := by
  intro n hn
  rw [classical_eq, initial_eq, later_eq] at hn
  simp only [List.mem_append, List.mem_map, List.mem_filter] at hn
  rcases hn with (⟨p, ⟨hp, -⟩, rfl⟩ | ⟨p, ⟨hp, -⟩, rfl⟩) | ⟨p, ⟨hp, -⟩, rfl⟩ <;>
    exact tagged_sub_base _ (List.mem_map_of_mem hp)

/-- ... and are pairwise disjoint without repetitions. -/
theorem classes_nodup : (Data.classical ++ Data.initialModular ++ Data.laterModular).Nodup := by
  have hinj := List.inj_on_of_nodup_map tagged_nodup
  have key : ∀ k, ((Data.tagged.filter (fun p => p.2 = k)).map (·.1)).Nodup := fun k =>
    tagged_nodup.sublist (List.filter_sublist.map _)
  have disj : ∀ k k', k ≠ k' → ∀ x ∈ (Data.tagged.filter (fun p => p.2 = k)).map (·.1),
      ∀ y ∈ (Data.tagged.filter (fun p => p.2 = k')).map (·.1), x ≠ y := by
    intro k k' hk x hx y hy e
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx hy
    obtain ⟨p, ⟨hp, hpk⟩, rfl⟩ := hx
    obtain ⟨q, ⟨hq, hqk⟩, rfl⟩ := hy
    have := hinj hp hq e
    subst this
    exact hk (hpk ▸ hqk)
  rw [classical_eq, initial_eq, later_eq, List.nodup_append, List.nodup_append]
  refine ⟨⟨key 0, key 1, disj 0 1 (by decide)⟩, key 2, fun x hx y hy => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact disj 0 2 (by decide) x hx y hy
  · exact disj 1 2 (by decide) x hx y hy

lemma natCast_ne_zero_256 {a : ℕ} (ha : a < 256) (h8 : a % 8 = 4) : (a : ZMod 256) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  omega

/-- **Conditional universal theorem** for modulus `256`, generic in the coupling family. -/
theorem universal_of_rules256 (rule : ∀ a, a < 256 → a % 8 = 4 → ResidueRule 256 a)
    (hF : ∀ a (ha : a < 256) (h8 : a % 8 = 4), ∀ j < (rule a ha h8).h, MHExists 256 (a + 256 * j)) :
    ∀ L, 0 < L → MHExists 256 (4 * L) := by
  intro L hL
  obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := L) (by omega)
  have ha : 4 * u % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h8 : 4 * u % 256 % 8 = 4 := by obtain ⟨t, rfl⟩ := hu; omega
  have hbase := residue_induction (rule _ ha h8) (hF _ ha h8) (4 * u / 256)
  rw [Nat.mod_add_div] at hbase
  have := mhExists_pow_two_mul hbase s
  convert this using 1; ring

end Hadamard256
