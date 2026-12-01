import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite counting for sampling one column from every full block.
An absent site denotes a column in a remainder. Every estimate is stated
over the natural numbers with denominators cleared. -/
namespace CornerRemoval.Sampling

open Finset

variable {B : Type*} [DecidableEq B] [Fintype B] {L : ℕ}

def selected (ω : B → Fin L) : Option (B × Fin L) → Prop
  | none => False
  | some (b, i) => ω b = i

instance (ω : B → Fin L) (s : Option (B × Fin L)) : Decidable (selected ω s) := by
  cases s with
  | none => exact isFalse id
  | some p => exact decEq (ω p.1) p.2

private theorem restrict_coordinate (s : B → Finset (Fin L)) (b : B) (a : Fin L)
    (ha : a ∈ s b) :
    ((Fintype.piFinset s).filter (fun ω => ω b = a)).card * (s b).card =
      (Fintype.piFinset s).card := by
  rw [Fintype.card_filter_piFinset_eq_of_mem s b ha, Fintype.card_piFinset]
  exact Finset.prod_erase_mul _ _ (mem_univ b)

theorem one_coordinate_count (b : B) (a : Fin L) :
    (univ.filter (fun ω : B → Fin L => ω b = a)).card * L = Fintype.card (B → Fin L) := by
  simpa using restrict_coordinate (fun _ : B => univ) b a (mem_univ a)

theorem two_coordinate_count {b c : B} (h : b ≠ c) (a e : Fin L) :
    (univ.filter (fun ω : B → Fin L => ω b = a ∧ ω c = e)).card * L ^ 2 =
      Fintype.card (B → Fin L) := by
  let s : B → Finset (Fin L) := fun _ => univ
  let t := Function.update s b {a}
  have ht : t c = univ := Function.update_of_ne h.symm _ _
  have hpi : Fintype.piFinset t = univ.filter (fun ω : B → Fin L => ω b = a) := by
    simpa [s, t] using Fintype.piFinset_update_singleton_eq_filter_piFinset_eq s b (mem_univ a)
  have hstep := restrict_coordinate t c e (ht ▸ mem_univ e)
  rw [hpi, ht, filter_filter] at hstep
  simp only [card_univ, Fintype.card_fin] at hstep
  rw [pow_two, ← Nat.mul_assoc, hstep, one_coordinate_count]

theorem selected_count (s : Option (B × Fin L)) :
    (univ.filter (fun ω : B → Fin L => selected ω s)).card * L ≤ Fintype.card (B → Fin L) := by
  cases s with
  | none =>
    have hz : univ.filter (fun ω : B → Fin L => selected ω none) = ∅ := filter_false_of_mem (by simp [selected])
    simp [hz]
  | some p => exact (one_coordinate_count p.1 p.2).le

theorem both_count {s t : Option (B × Fin L)}
    (distinct : ∀ b i, s = some (b, i) → t ≠ some (b, i)) :
    (univ.filter (fun ω : B → Fin L => selected ω s ∧ selected ω t)).card * L ^ 2 ≤
      Fintype.card (B → Fin L) := by
  obtain _ | ⟨b, a⟩ := s
  · have hz : univ.filter (fun ω : B → Fin L => selected ω none ∧ selected ω t) = ∅ :=
      filter_false_of_mem (fun _ _ h => h.1)
    simp [hz]
  obtain _ | ⟨c, e⟩ := t
  · have hz : univ.filter (fun ω : B → Fin L => selected ω (some (b,a)) ∧ selected ω none) = ∅ :=
      filter_false_of_mem (fun _ _ h => h.2)
    simp [hz]
  have hid : univ.filter (fun ω : B → Fin L => selected ω (some (b,a)) ∧ selected ω (some (c,e))) =
      univ.filter (fun ω : B → Fin L => ω b = a ∧ ω c = e) := by
    ext ω
    constructor <;> intro h <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
  rw [hid]
  by_cases h : b = c
  · subst c
    have hae : a ≠ e := fun he => distinct b a rfl (by rw [he])
    have hempty : (univ.filter (fun ω : B → Fin L => ω b = a ∧ ω b = e)) = ∅ := by
      apply filter_false_of_mem
      intro ω _ hh
      exact hae (hh.1.symm.trans hh.2)
    change (univ.filter (fun ω : B → Fin L => ω b = a ∧ ω b = e)).card * L ^ 2 ≤ _
    simp [hempty]
  · exact (two_coordinate_count h a e).le

section Averaging

variable {Ω I J R : Type*} [Fintype Ω] [DecidableEq R]

/-- Rows to discard for the witnesses whose events occurred. -/
noncomputable def affectedRows (indices : Finset I) (event : Ω → I → Prop)
    (rows : I → Finset R) (ω : Ω) : Finset R := by
  classical
  exact (indices.filter (event ω)).biUnion rows

/-- Count a union of exceptional row sets by interchanging outcomes and witnesses. -/
theorem total_affected_le (indices : Finset I) (event : Ω → I → Prop)
    [∀ ω, DecidablePred (event ω)] [∀ i, DecidablePred (fun ω => event ω i)]
    (rows : I → Finset R) (den : ℕ) (budget : I → ℕ)
    (frequency : ∀ i ∈ indices,
      (univ.filter (fun ω => event ω i)).card * den ≤ Fintype.card Ω * budget i) :
    (∑ ω, (affectedRows indices event rows ω).card * den) ≤
      Fintype.card Ω * ∑ i ∈ indices, budget i * (rows i).card := by
  classical
  calc
    _ ≤ ∑ ω, ∑ i ∈ indices, if event ω i then (rows i).card * den else 0 := by
      apply sum_le_sum
      intro ω _
      rw [← sum_filter, ← sum_mul]
      have hid : affectedRows indices event rows ω = (indices.filter (event ω)).biUnion rows := by
        ext
        simp [affectedRows]
      rw [hid]
      exact Nat.mul_le_mul_right den card_biUnion_le
    _ = ∑ i ∈ indices, ((univ.filter (fun ω => event ω i)).card * den) * (rows i).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (rows i).card (frequency i hi)

/-- There is a sample whose exceptional-row count satisfies the numerator
bound. This form also covers the single-residue transversal sampler. -/
theorem exists_affected_le [Nonempty Ω] (indices : Finset I) (event : Ω → I → Prop)
    [∀ ω, DecidablePred (event ω)] [∀ i, DecidablePred (fun ω => event ω i)]
    (rows : I → Finset R) (den : ℕ) (budget : I → ℕ)
    (frequency : ∀ i ∈ indices,
      (univ.filter (fun ω => event ω i)).card * den ≤ Fintype.card Ω * budget i) :
    ∃ ω, (affectedRows indices event rows ω).card * den ≤
      ∑ i ∈ indices, budget i * (rows i).card := by
  classical
  have havg := total_affected_le indices event rows den budget frequency
  obtain ⟨ω, _, hω⟩ := exists_le_of_sum_le (f := fun ω => (affectedRows indices event rows ω).card * den)
    (g := fun _ => ∑ i ∈ indices, budget i * (rows i).card) univ_nonempty (by simpa using havg)
  exact ⟨ω, hω⟩

end Averaging

section BlockSample

variable {I J R : Type*} [DecidableEq R]

/-- One outcome simultaneously bounds rows marked at a sampled column and
rows in the covers of sampled column pairs. Sites in both arguments use
the very same outcome. -/
theorem exists_good_block_sample (hL : 0 < L) (marks : Finset I) (pairs : Finset J)
    (markSite : I → Option (B × Fin L)) (markRow : I → R)
    (first second : J → Option (B × Fin L)) (cover : J → Finset R)
    (distinct : ∀ j ∈ pairs, ∀ b i, first j = some (b, i) → second j ≠ some (b, i)) :
    ∃ ω : B → Fin L,
      (affectedRows marks (fun ω i => selected ω (markSite i)) (fun i => {markRow i}) ω ∪
        affectedRows pairs (fun ω j => selected ω (first j) ∧ selected ω (second j)) cover ω).card
          * L ^ 2 ≤ marks.card * L + ∑ j ∈ pairs, (cover j).card := by
  classical
  let : Nonempty (B → Fin L) := ⟨fun _ => ⟨0, hL⟩⟩
  let a (ω : B → Fin L) := affectedRows marks (fun ω i => selected ω (markSite i)) (fun i => {markRow i}) ω
  let b (ω : B → Fin L) := affectedRows pairs (fun ω j => selected ω (first j) ∧ selected ω (second j)) cover ω
  have hmark := total_affected_le marks (fun ω i => selected ω (markSite i))
    (fun i => {markRow i}) (L ^ 2) (fun _ => L) (by
      intro i _
      rw [pow_two, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right L (selected_count (markSite i)))
  have hpair := total_affected_le pairs (fun ω j => selected ω (first j) ∧ selected ω (second j))
    cover (L ^ 2) (fun _ => 1) (by
      intro j hj
      simpa using both_count (distinct j hj))
  have havg : ∑ ω, (a ω ∪ b ω).card * L ^ 2 ≤ ∑ _ω : B → Fin L, (marks.card * L + ∑ j ∈ pairs, (cover j).card) := calc
    _ ≤ ∑ ω, ((a ω).card * L ^ 2 + (b ω).card * L ^ 2) := by
      apply sum_le_sum
      intro ω _
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (card_union_le _ _)
    _ ≤ _ := by
      rw [sum_add_distrib]
      simpa [a, b, Nat.mul_add] using Nat.add_le_add hmark hpair
  obtain ⟨ω, _, hω⟩ := exists_le_of_sum_le univ_nonempty havg
  exact ⟨ω, hω⟩

/-- Sampling a common residue gives a transversal with at most
`marks.card / L` discarded rows. -/
theorem exists_good_residue (hL : 0 < L) (marks : Finset I) (residue : I → Fin L) (row : I → R) :
    ∃ q : Fin L, (affectedRows marks (fun q i => q = residue i) (fun i => {row i}) q).card * L
      ≤ marks.card := by
  classical
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have h := exists_affected_le marks (fun q i => q = residue i) (fun i => {row i}) L
    (fun _ => 1) (by
      intro i _
      have hid : univ.filter (fun ω : Fin L => ω = residue i) = {residue i} := by
        ext q
        constructor
        · intro h
          exact mem_singleton.mpr (mem_filter.mp h).2
        · intro h
          exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mp h⟩
      rw [hid]
      simp)
  simpa using h

end BlockSample

end CornerRemoval.Sampling
