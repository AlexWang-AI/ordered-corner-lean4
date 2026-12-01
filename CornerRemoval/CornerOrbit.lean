import CornerRemoval.Basic
import Mathlib.Data.Fin.Rev

/-! The eight single-exception binary patterns. Reversal of one of the two
orders and complementation of all entries preserve the edit and copy counts. -/
namespace CornerRemoval.Orbit

open Finset

abbrev Pattern := Bool → Bool → Bool

/-- False denotes the upper row or left column; true denotes the lower row
or right column. All bits equal `background` except at `(row,col)`. -/
def cornerPattern (row col background : Bool) : Pattern :=
  fun i j => if i = row ∧ j = col then !background else background

def bitMatches (bit : Bool) (P : Prop) : Prop := if bit then P else ¬P

def patternCopy {r c : ℕ} (Q : Pattern) (M : Rect r c) (p : Pair r) (q : Pair c) : Prop :=
  p.1 < p.2 ∧ q.1 < q.2 ∧ bitMatches (Q false false) (M p.1 q.1) ∧
    bitMatches (Q false true) (M p.1 q.2) ∧ bitMatches (Q true false) (M p.2 q.1) ∧
    bitMatches (Q true true) (M p.2 q.2)

noncomputable def patternCopies {r c : ℕ} (Q : Pattern) (M : Rect r c) :
    Finset (Pair r × Pair c) := by classical exact univ.filter (fun w => patternCopy Q M w.1 w.2)

def patternFree {r c : ℕ} (Q : Pattern) (M : Rect r c) := ∀ p q, ¬ patternCopy Q M p q

private theorem exists_repair {r c : ℕ} (Q : Pattern) (M : Rect r c) :
    ∃ k : ℕ, ∃ A : Rect r c, patternFree Q A ∧ cost M A = k := by
  let A : Rect r c := fun _ _ => Q false false = false
  refine ⟨_, A, ?_, rfl⟩
  intro p q h
  have htop := h.2.2.1
  cases hh : Q false false <;> simp [bitMatches, A, hh] at htop

noncomputable def patternDistance {r c : ℕ} (Q : Pattern) (M : Rect r c) : ℕ := by
  classical exact Nat.find (exists_repair Q M)

theorem pattern_attained {r c : ℕ} (Q : Pattern) (M : Rect r c) :
    ∃ A, patternFree Q A ∧ cost M A = patternDistance Q M := by
  classical exact Nat.find_spec (exists_repair Q M)

theorem pattern_le_cost {r c : ℕ} (Q : Pattern) (M A : Rect r c) (ha : patternFree Q A) :
    patternDistance Q M ≤ cost M A := by
  classical exact Nat.find_min' (exists_repair Q M) ⟨A, ha, rfl⟩

private def ix {n : ℕ} (rev : Bool) (i : Fin n) := if rev then i.rev else i
private def reindex {n : ℕ} (rev : Bool) (p : Pair n) : Pair n :=
  if rev then (p.2.rev,p.1.rev) else p

@[simp] private theorem ix_twice {n : ℕ} (b : Bool) (x : Fin n) : ix b (ix b x) = x := by
  cases b <;> simp [ix]

@[simp] private theorem reindex_twice {n : ℕ} (b : Bool) (x : Pair n) :
    reindex b (reindex b x) = x := by cases b <;> simp [reindex]

def transform {r c : ℕ} (row col background : Bool) (M : Rect r c) : Rect r c :=
  fun i j => bitMatches background (M (ix row i) (ix (!col) j))

@[simp] private theorem transform_twice {r c : ℕ} (row col bg : Bool) (M : Rect r c) :
    transform row col bg (transform row col bg M) = M := by
  classical
  funext i j
  apply propext
  cases bg <;> simp [transform, bitMatches]

private theorem isCopy_transform {r c : ℕ} (row col bg : Bool) (M : Rect r c) (p : Pair r) (q : Pair c) :
    IsCopy (transform row col bg M) (reindex row p) (reindex (!col) q) ↔
      patternCopy (cornerPattern row col bg) M p q := by
  classical
  cases row <;> cases col <;> cases bg <;>
    simp [IsCopy, transform, reindex, ix, patternCopy, bitMatches, cornerPattern] <;> tauto

private theorem free_transform {r c : ℕ} (row col bg : Bool) (M : Rect r c) :
    Free (transform row col bg M) ↔ patternFree (cornerPattern row col bg) M := by
  constructor
  · intro hf p q hp
    exact hf _ _ ((isCopy_transform row col bg M p q).mpr hp)
  · intro hf p q hp
    apply hf (reindex row p) (reindex (!col) q)
    apply (isCopy_transform ..).mp
    simpa only [reindex_twice] using hp

theorem copy_count_transform {r c : ℕ} (row col bg : Bool) (M : Rect r c) :
    (patternCopies (cornerPattern row col bg) M).card = (copies (transform row col bg M)).card := by
  classical
  let f (x : Pair r × Pair c) := (reindex row x.1, reindex (!col) x.2)
  apply card_bijective f (Function.Involutive.bijective (f := f) (by intro x; simp [f]))
  rintro ⟨p,q⟩
  simp only [patternCopies, mem_filter, mem_univ, true_and, f, mem_copies]
  exact (isCopy_transform ..).symm

theorem edit_cost_transform {r c : ℕ} (row col bg : Bool) (M A : Rect r c) :
    cost (transform row col bg M) (transform row col bg A) = cost M A := by
  classical
  let f (x : Cell r c) := (ix row x.1, ix (!col) x.2)
  apply card_bijective f (Function.Involutive.bijective (f := f) (by intro x; simp [f]))
  rintro ⟨i,j⟩
  simp only [mem_mismatches, f, transform]
  cases bg <;> simp [bitMatches]
  tauto

theorem distance_transform {r c : ℕ} (row col bg : Bool) (M : Rect r c) :
    patternDistance (cornerPattern row col bg) M = distance (transform row col bg M) := by
  apply le_antisymm
  · obtain ⟨A, hA, hc⟩ := distance_attained (transform row col bg M)
    have hp := (free_transform row col bg (transform row col bg A)).mp (by simpa using hA)
    have he := edit_cost_transform row col bg M (transform row col bg A)
    rw [transform_twice, hc] at he
    exact (pattern_le_cost _ M _ hp).trans_eq he.symm
  · obtain ⟨A, ha, hc⟩ := pattern_attained (cornerPattern row col bg) M
    have hf := (free_transform row col bg A).mpr ha
    exact (distance_le_cost _ _ hf).trans_eq ((edit_cost_transform row col bg M A).trans hc)

def weight (Q : Pattern) : ℕ := [Q false false, Q false true, Q true false, Q true true].count true

/-- A four-bit truth table is a transformed corner exactly when it has
either a single one or a single zero. This finite truth-table check is
reduced by the Lean kernel. -/
theorem weight_iff_corner : ∀ Q : Pattern,
    (weight Q = 1 ∨ weight Q = 3) ↔ ∃ row col bg : Bool, Q = cornerPattern row col bg := by
  decide

/-- The same numerical exponent and constant hold for every single-one
and single-zero ordered pattern. -/
theorem removal_all_corners
    (main : ∀ {n : ℕ}, 2 ≤ n → ∀ M : Rect n n, (editDensity M / 9)^10 ≤ copyDensity M)
    {n : ℕ} (hn : 2 ≤ n) (Q : Pattern) (hQ : weight Q = 1 ∨ weight Q = 3) (M : Rect n n) :
    (((patternDistance Q M : ℝ)/(n:ℝ)^2)/9)^10 ≤ ((patternCopies Q M).card:ℝ)/(n:ℝ)^4 := by
  obtain ⟨row, col, bg, rfl⟩ := (weight_iff_corner Q).mp hQ
  rw [distance_transform, copy_count_transform]
  exact main hn _

/-- The two symmetries needed for the three non-corner representatives. -/
def transposeComplementPattern (transp compl : Bool) (Q : Pattern) : Pattern :=
  fun i j =>
    let b := if transp then Q j i else Q i j
    if compl then !b else b

def transposeComplement {n : ℕ} (transp compl : Bool) (M : Rect n n) : Rect n n :=
  fun i j =>
    let p := if transp then M j i else M i j
    if compl then ¬p else p

private def swapPair {X : Type*} (transp : Bool) (x : X × X) : X × X :=
  if transp then x.swap else x

@[simp] private theorem swapPair_twice {X : Type*} (t : Bool) (x : X × X) :
    swapPair t (swapPair t x) = x := by cases t <;> simp [swapPair]

@[simp] private theorem transposeComplement_twice {n : ℕ} (t b : Bool) (M : Rect n n) :
    transposeComplement t b (transposeComplement t b M) = M := by
  classical
  funext i j
  apply propext
  cases t <;> cases b <;> simp [transposeComplement]

private theorem negateMatch (b : Bool) (p : Prop) : bitMatches (!b) p ↔ bitMatches b (¬p) := by
  classical
  cases b <;> simp [bitMatches]

private theorem patternCopy_symm {n : ℕ} (t b : Bool) (Q : Pattern) (M : Rect n n) (w : Pair n × Pair n) :
    patternCopy (transposeComplementPattern t b Q) M w.1 w.2 ↔
      patternCopy Q (transposeComplement t b M) (swapPair t w).1 (swapPair t w).2 := by
  cases t <;> cases b <;>
    simp [transposeComplementPattern, transposeComplement, patternCopy, swapPair, negateMatch, and_left_comm]

theorem patternCounts_symm {n : ℕ} (t b : Bool) (Q : Pattern) (M : Rect n n) :
    (patternCopies (transposeComplementPattern t b Q) M).card =
      (patternCopies Q (transposeComplement t b M)).card := by
  classical
  apply card_bijective (swapPair t) (Function.Involutive.bijective (swapPair_twice t))
  intro w
  simp only [patternCopies, mem_filter, mem_univ, true_and]
  exact patternCopy_symm ..

private theorem patternFree_symm {n : ℕ} (t b : Bool) (Q : Pattern) (M : Rect n n) :
    patternFree (transposeComplementPattern t b Q) M ↔ patternFree Q (transposeComplement t b M) := by
  constructor
  · intro hf p q hp
    let w := swapPair t (p,q)
    apply hf w.1 w.2
    apply (patternCopy_symm t b Q M w).mpr
    simpa only [w, swapPair_twice] using hp
  · intro hf p q hp
    exact hf _ _ ((patternCopy_symm t b Q M (p,q)).mp hp)

private theorem edit_cost_symm {n : ℕ} (t b : Bool) (M A : Rect n n) :
    cost (transposeComplement t b M) (transposeComplement t b A) = cost M A := by
  classical
  apply card_bijective (swapPair t) (Function.Involutive.bijective (swapPair_twice t))
  intro w
  simp only [mem_mismatches]
  cases t <;> cases b <;> simp [transposeComplement, swapPair]
  all_goals tauto

theorem patternDistance_symm {n : ℕ} (t b : Bool) (Q : Pattern) (M : Rect n n) :
    patternDistance (transposeComplementPattern t b Q) M =
      patternDistance Q (transposeComplement t b M) := by
  apply le_antisymm
  · obtain ⟨A, ha, hc⟩ := pattern_attained Q (transposeComplement t b M)
    have hf := (patternFree_symm t b Q (transposeComplement t b A)).mpr (by simpa using ha)
    have he := edit_cost_symm t b M (transposeComplement t b A)
    rw [transposeComplement_twice, hc] at he
    exact (pattern_le_cost _ M _ hf).trans_eq he.symm
  · obtain ⟨A, ha, hc⟩ := pattern_attained (transposeComplementPattern t b Q) M
    have hf := (patternFree_symm t b Q A).mp ha
    exact (pattern_le_cost _ _ _ hf).trans_eq ((edit_cost_symm t b M A).trans hc)

def constantRep : Pattern := fun _ _ => false
def stripeRep : Pattern := fun i _ => i
def diagonalRep : Pattern := fun i j => i == j

/-- Exhaustive, kernel-reduced partition of all sixteen four-bit tables. -/
theorem sixteen_partition : ∀ Q : Pattern, (weight Q = 1 ∨ weight Q = 3) ∨
    ∃ t b : Bool, Q = transposeComplementPattern t b constantRep ∨
      Q = transposeComplementPattern t b stripeRep ∨ Q = transposeComplementPattern t b diagonalRep := by
  decide

def PolynomialRemoval (Q : Pattern) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, 0 < k ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ M : Rect n n,
    (((patternDistance Q M : ℝ)/(n:ℝ)^2)/C)^k ≤ ((patternCopies Q M).card:ℝ)/(n:ℝ)^4

theorem removal_symm (t b : Bool) {Q : Pattern} (hQ : PolynomialRemoval Q) :
    PolynomialRemoval (transposeComplementPattern t b Q) := by
  obtain ⟨C, hC, k, hk, h⟩ := hQ
  refine ⟨C, hC, k, hk, ?_⟩
  intro n hn M
  rw [patternCounts_symm, patternDistance_symm]
  exact h hn _

/-- Combining a proof of the ordered corner with the established removal
theorems for a constant, a stripe, and a diagonal covers all sixteen
single forbidden patterns. The latter three results are explicit inputs. -/
theorem sixteen_patterns_of_three_representatives
    (main : ∀ {n : ℕ}, 2 ≤ n → ∀ M : Rect n n, (editDensity M / 9)^10 ≤ copyDensity M)
    (constant : PolynomialRemoval constantRep) (stripe : PolynomialRemoval stripeRep)
    (diagonal : PolynomialRemoval diagonalRep) (Q : Pattern) : PolynomialRemoval Q := by
  rcases sixteen_partition Q with hcorner | ⟨t,b,h | h | h⟩
  · exact ⟨9, by norm_num, 10, by decide, fun hn M => removal_all_corners main hn Q hcorner M⟩
  · exact h ▸ removal_symm t b constant
  · exact h ▸ removal_symm t b stripe
  · exact h ▸ removal_symm t b diagonal

end CornerRemoval.Orbit
