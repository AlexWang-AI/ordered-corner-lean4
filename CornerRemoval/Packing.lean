import CornerRemoval.Transversal

namespace CornerRemoval

open Finset

variable {n : ℕ}

/-- All four entries of a copy, including its upper-right zero. -/
def copyCells (w : Pair n × Pair n) : Finset (Cell n n) :=
  {(w.1.1,w.2.1), (w.1.1,w.2.2), (w.1.2,w.2.1), (w.1.2,w.2.2)}

def IsPacking (M : Rect n n) (P : Finset (Pair n × Pair n)) : Prop :=
  P ⊆ copies M ∧ (P : Set (Pair n × Pair n)).PairwiseDisjoint (copyCells (n := n))

private theorem copyCells_card {M : Rect n n} {w : Pair n × Pair n} (h : w ∈ copies M) :
    (copyCells w).card = 4 := by
  rcases w with ⟨⟨i,j⟩,⟨a,b⟩⟩
  have hc := mem_copies.mp h
  have hij : i ≠ j := hc.1.ne
  have hab : a ≠ b := hc.2.1.ne
  simp [copyCells, hij, hab]

/-- A maximum entry-disjoint packing yields a transversal with exactly four
entries per copy. The supremum is attained over a finite collection. -/
theorem maximum_packing_transversal (M : Rect n n) :
    ∃ P, IsPacking M P ∧ (∀ Q, IsPacking M Q → Q.card ≤ P.card) ∧
      Hits M (P.biUnion copyCells) ∧ (P.biUnion copyCells).card = 4 * P.card := by
  classical
  let admissible := (copies M).powerset.filter (IsPacking M)
  have hadm (P : Finset (Pair n × Pair n)) : P ∈ admissible ↔ IsPacking M P := by
    simp only [admissible, mem_filter, mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1,h⟩⟩
  have hne : admissible.Nonempty := ⟨∅, (hadm ∅).mpr (by simp [IsPacking])⟩
  obtain ⟨P,hP,hmax⟩ := admissible.exists_max_image Finset.card hne
  have hpack := (hadm P).mp hP
  refine ⟨P,hpack,fun Q hQ => hmax Q ((hadm Q).mpr hQ), ?_, ?_⟩
  · intro p q hc
    let w : Pair n × Pair n := (p,q)
    by_contra! avoid
    have dis : Disjoint (copyCells w) (P.biUnion copyCells) := by
      apply Finset.disjoint_left.mpr
      intro z hz
      simp [copyCells, w] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact avoid.1
      · exact avoid.2.1
      · exact avoid.2.2.1
      · exact avoid.2.2.2
    have outside : w ∉ P := by
      intro hw
      exact avoid.1 (mem_biUnion.mpr ⟨w,hw,by simp [copyCells,w]⟩)
    have add : IsPacking M (insert w P) := by
      refine ⟨Finset.insert_subset (mem_copies.mpr hc) hpack.1, ?_⟩
      rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hpack.2, fun y hy _ => (Finset.disjoint_biUnion_right _ _ _).mp dis y hy⟩
    have contra := hmax (insert w P) ((hadm _).mpr add)
    simp [outside] at contra
  · rw [Finset.card_biUnion hpack.2]
    calc ∑ w ∈ P, (copyCells w).card = ∑ _w ∈ P, 4 :=
           Finset.sum_congr rfl (fun w hw => copyCells_card (hpack.1 hw))
         _ = 4 * P.card := by simp [Nat.mul_comm]

/-- Entry-disjoint copy density is at least the cube of edit density divided
by 256. The witnessing packing has maximum cardinality. -/
theorem packing_density {n : ℕ} (hn : 0 < n) (M : Rect n n) :
    ∃ P, IsPacking M P ∧ (∀ Q, IsPacking M Q → Q.card ≤ P.card) ∧
      (editDensity M)^3 / 256 ≤ (P.card : ℝ)/(n : ℝ)^2 := by
  obtain ⟨P,hpack,hmax,hit,hcard⟩ := maximum_packing_transversal M
  refine ⟨P,hpack,hmax,?_⟩
  let T := P.biUnion copyCells
  let t : ℝ := (T.card : ℝ)/(n : ℝ)^2
  let x := t^(1/3 : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcube : x^3 = t := by
    rw [show x^3 = x^(3 : ℝ) by norm_cast, ← Real.rpow_mul ht]
    norm_num
  obtain ⟨he, he'⟩ := transversal_estimates hn M T hit
  have hbound : editDensity M ≤ 4*x := he.trans he'
  have hpos : 0 ≤ editDensity M := by dsimp [editDensity]; positivity
  have hth : (editDensity M)^3 ≤ 64*t := by
    calc (editDensity M)^3 ≤ (4*x)^3 := pow_le_pow_left₀ hpos hbound 3
         _ = 64*t := by rw [mul_pow,hcube]; norm_num
  have heq : t = 4*((P.card : ℝ)/(n : ℝ)^2) := by
    simp only [t,T,hcard,Nat.cast_mul,Nat.cast_ofNat]
    ring
  linarith

end CornerRemoval
