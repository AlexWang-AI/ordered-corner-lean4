import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! Finite, ordered copies and unrestricted binary entry edits.
Rows and columns carry their original finite orders. A true proposition is
a one-entry. This representation admits both directions of editing. -/
namespace CornerRemoval

abbrev Rect (r c : ℕ) := Fin r → Fin c → Prop
abbrev Cell (r c : ℕ) := Fin r × Fin c
abbrev Pair (n : ℕ) := Fin n × Fin n

def IsCopy {r c : ℕ} (M : Rect r c) (p : Pair r) (q : Pair c) : Prop :=
  p.1 < p.2 ∧ q.1 < q.2 ∧ M p.1 q.1 ∧ ¬ M p.1 q.2 ∧ M p.2 q.1 ∧ M p.2 q.2

noncomputable def copies {r c : ℕ} (M : Rect r c) : Finset (Pair r × Pair c) := by
  classical exact Finset.univ.filter fun w => IsCopy M w.1 w.2

def Free {r c : ℕ} (M : Rect r c) : Prop := ∀ p q, ¬ IsCopy M p q

noncomputable def mismatches {r c : ℕ} (A B : Rect r c) : Finset (Cell r c) := by
  classical exact Finset.univ.filter fun x => ¬ (A x.1 x.2 ↔ B x.1 x.2)

noncomputable abbrev cost {r c : ℕ} (A B : Rect r c) := (mismatches A B).card

private theorem repair_exists {r c : ℕ} (M : Rect r c) :
    ∃ k : ℕ, ∃ A : Rect r c, Free A ∧ cost M A = k := by
  let Z : Rect r c := fun _ _ => False
  exact ⟨_, Z, fun _ _ h => h.2.2.1, rfl⟩

noncomputable def distance {r c : ℕ} (M : Rect r c) : ℕ := by
  classical exact Nat.find (repair_exists M)

theorem distance_attained {r c : ℕ} (M : Rect r c) :
    ∃ A : Rect r c, Free A ∧ cost M A = distance M := by
  classical exact Nat.find_spec (repair_exists M)

theorem distance_le_cost {r c : ℕ} (M A : Rect r c) (ha : Free A) :
    distance M ≤ cost M A := by
  classical exact Nat.find_min' (repair_exists M) ⟨A, ha, rfl⟩

@[simp] theorem mem_copies {r c : ℕ} {M : Rect r c} {p : Pair r} {q : Pair c} :
    (p,q) ∈ copies M ↔ IsCopy M p q := by classical simp [copies]

@[simp] theorem mem_mismatches {r c : ℕ} {A B : Rect r c} {x : Cell r c} :
    x ∈ mismatches A B ↔ ¬ (A x.1 x.2 ↔ B x.1 x.2) := by classical simp [mismatches]

@[simp] theorem cost_self {r c : ℕ} (M : Rect r c) : cost M M = 0 := by
  classical simp [cost, mismatches]

theorem cost_triangle {r c : ℕ} (A B C : Rect r c) :
    cost A C ≤ cost A B + cost B C := by
  classical
  refine (Finset.card_le_card (t := mismatches A B ∪ mismatches B C) ?_).trans
    (Finset.card_union_le ..)
  intro x hx
  simp only [Finset.mem_union, mem_mismatches] at *
  tauto

theorem free_iff_no_copies {r c : ℕ} (M : Rect r c) :
    Free M ↔ (copies M).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨p,q⟩; simpa using h p q
  · intro h p q; simpa using h (p,q)

theorem distance_zero_iff {r c : ℕ} (M : Rect r c) : distance M = 0 ↔ Free M := by
  classical
  constructor
  · intro hz
    obtain ⟨A, ha, hc⟩ := distance_attained M
    have hem : mismatches M A = ∅ := Finset.card_eq_zero.mp (hc.trans hz)
    have heq : M = A := by
      funext i j
      apply propext
      by_contra h
      have hm : (i,j) ∈ mismatches M A := mem_mismatches.mpr h
      simp [hem] at hm
    exact heq ▸ ha
  · intro h
    simpa using distance_le_cost M M h

noncomputable def editDensity {n : ℕ} (M : Rect n n) : ℝ :=
  (distance M : ℝ) / (n : ℝ)^2
noncomputable def copyDensity {n : ℕ} (M : Rect n n) : ℝ :=
  ((copies M).card : ℝ) / (n : ℝ)^4

def Hits {r c : ℕ} (M : Rect r c) (T : Finset (Cell r c)) : Prop :=
  ∀ p q, IsCopy M p q →
    (p.1,q.1) ∈ T ∨ (p.1,q.2) ∈ T ∨ (p.2,q.1) ∈ T ∨ (p.2,q.2) ∈ T

end CornerRemoval
