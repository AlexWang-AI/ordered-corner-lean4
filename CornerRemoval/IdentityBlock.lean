import CornerRemoval.CornerOrbit
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Compatible chain repair for the two-by-two ordered identity. The score
of each column is its original number of ones. Thresholding each row in that
common score order makes the repaired rows nested. Strict score differences
lift all disagreements to original rows, including when two independently
edited blocks are compared. -/

namespace CornerRemoval.Identity
open Finset

variable {r n : ℕ}

/-- Count both orientations of a mixed column pair. -/
noncomputable def mixedPairs (A : Rect r n) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun p => (∃ i, A i p.1 ∧ ¬ A i p.2) ∧ (∃ j, A j p.2 ∧ ¬ A j p.1)

/-- A finite score threshold repair of one arbitrary binary block. Its rows
form an inclusion chain, and every oriented disagreement lifts to an original
row in the same block. The cost is at most twice the height times the integer
square root of the number of oriented mixed column pairs. -/
theorem compatible_chain_repair (A : Rect r n) :
    ∃ C : Rect r n, (∀ i j, (∀ c, C i c → C j c) ∨ (∀ c, C j c → C i c)) ∧
      (∀ i c d, C i c → ¬ C i d → ∃ j, A j c ∧ ¬ A j d) ∧
      cost A C ≤ r * (2 * Nat.sqrt (mixedPairs A).card) := by
  classical
  let supp (c : Fin n) := univ.filter (fun i => A i c)
  let score (c : Fin n) := (supp c).card
  let Q := (mixedPairs A).card
  let s := Nat.sqrt Q
  let pref (i : Fin r) (a : Fin n) := univ.filter fun c => A i c ∧ score c ≤ score a
  let U (i : Fin r) := univ.filter fun c => A i c ∧ (pref i c).card ≤ s
  let C : Rect r n := fun i c => ∃ a, A i a ∧ a ∉ U i ∧ score a ≤ score c
  let V (i : Fin r) := univ.filter fun d => ¬ A i d ∧ C i d
  have monotone_score (i : Fin r) {c d : Fin n} (hcd : score c ≤ score d) :
      C i c → C i d := by
    rintro ⟨a,ha,hn,hle⟩
    exact ⟨a,ha,hn,hle.trans hcd⟩
  have hchain (i j : Fin r) : (∀ c, C i c → C j c) ∨ (∀ c, C j c → C i c) := by
    by_cases h : ∀ c, C i c → C j c
    · exact Or.inl h
    · push Not at h
      obtain ⟨c,hi,hj⟩ := h
      refine Or.inr (fun d hd => ?_)
      rcases le_total (score d) (score c) with h | h
      · exact (hj (monotone_score j h hd)).elim
      · exact monotone_score i h hi
  have suffices_witness {c d : Fin n} (h : ¬ supp c ⊆ supp d) : ∃ j, A j c ∧ ¬ A j d := by
    by_contra! hn
    apply h
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, hn j (mem_filter.mp hj).2⟩
  have lift (i : Fin r) (c d : Fin n) (hc : C i c) (hd : ¬ C i d) :
      ∃ j, A j c ∧ ¬ A j d := by
    apply suffices_witness
    exact fun sub => hd (monotone_score i (card_le_card sub) hc)
  have hU (i : Fin r) : (U i).card ≤ s := by
    by_cases h : (U i).Nonempty
    · obtain ⟨a,ha,htop⟩ := (U i).exists_max_image score h
      have sub : U i ⊆ pref i a := fun c hc =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.1, htop c hc⟩
      exact (card_le_card sub).trans (mem_filter.mp ha).2.2
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hV (i : Fin r) : (V i).card ≤ s := by
    by_cases h : (V i).Nonempty
    · obtain ⟨d,hd,hmin⟩ := (V i).exists_min_image score h
      obtain ⟨a,ha,hna,had⟩ := (mem_filter.mp hd).2.2
      have hlarge : s < (pref i a).card := lt_of_not_ge (fun h => hna (mem_filter.mpr ⟨mem_univ _,ha,h⟩))
      have sub : pref i a ×ˢ V i ⊆ mixedPairs A := by
        rintro ⟨x,y⟩ hxy
        obtain ⟨hx,hy⟩ := mem_product.mp hxy
        obtain ⟨hix,hxa⟩ := (mem_filter.mp hx).2
        have hiy := (mem_filter.mp hy).2.1
        apply mem_filter.mpr
        refine ⟨mem_univ _,⟨i,hix,hiy⟩,suffices_witness ?_⟩
        intro hsub
        have heq := Finset.eq_of_subset_of_card_le hsub ((hxa.trans had).trans (hmin y hy))
        have hm : i ∈ supp x := mem_filter.mpr ⟨mem_univ _,hix⟩
        rw [← heq] at hm
        exact hiy (mem_filter.mp hm).2
      have hc := card_le_card sub
      rw [card_product] at hc
      by_contra! hbig
      have hsq := Nat.mul_le_mul hlarge hbig
      have hlt := Nat.lt_succ_sqrt' Q
      change Q < s.succ ^ 2 at hlt
      change _ ≤ Q at hc
      rw [pow_two] at hlt
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  let sites (i : Fin r) := ({i} : Finset (Fin r)) ×ˢ (U i ∪ V i)
  have covered : mismatches A C ⊆ univ.biUnion sites := by
    rintro ⟨i,c⟩ he
    have hd := mem_mismatches.mp he
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,mem_product.mpr ⟨by simp,?_⟩⟩
    by_cases h : A i c
    · apply mem_union_left
      by_contra hn
      exact hd (iff_of_true h ⟨c,h,hn,le_rfl⟩)
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _,h,Classical.byContradiction (fun hn => hd (iff_of_false h hn))⟩
  have per (i : Fin r) : (sites i).card ≤ 2*s := by
    simp only [sites,card_product,card_singleton,one_mul]
    exact (card_union_le ..).trans (by have := hU i; have := hV i; omega)
  refine ⟨C,hchain,lift,(card_le_card covered).trans ?_⟩
  simpa [s,Q] using card_biUnion_le_card_mul univ sites (2*s) (fun i _ => per i)

/-- Any two blocks whose original rows were compatible can be repaired
independently by the construction above. -/
theorem cross_block_compatibility {r₁ r₂ n : ℕ} (A C : Rect r₁ n) (B D : Rect r₂ n)
    (hAC : ∀ i c d, C i c → ¬ C i d → ∃ j, A j c ∧ ¬ A j d)
    (hBD : ∀ i c d, D i c → ¬ D i d → ∃ j, B j c ∧ ¬ B j d)
    (free : ∀ i j c d, c < d → A i c → ¬ A i d → ¬ B j c → ¬ B j d) :
    ∀ i j c d, c < d → C i c → ¬ C i d → ¬ D j c → ¬ D j d := by
  intro i j c d hcd h₁ h₂ h₃ h₄
  obtain ⟨u,hu₁,hu₂⟩ := hAC i c d h₁ h₂
  obtain ⟨v,hv₁,hv₂⟩ := hBD j d c h₄ h₃
  exact free u v c d hcd hu₁ hu₂ hv₂ hv₁

/-- Both binary permutation patterns are avoided by this single repair of
the full block. The estimate counts mixed column pairs, with no restriction
on the ordering or on the number of distinct row types. -/
theorem diagonal_distance_le_mixed (A : Rect r n) (diagonal : Bool) :
    Orbit.patternDistance (fun i j => if i == j then diagonal else !diagonal) A ≤
      r * (2 * Nat.sqrt (mixedPairs A).card) := by
  obtain ⟨C,hchain,_,hc⟩ := compatible_chain_repair A
  refine (Orbit.pattern_le_cost _ A C ?_).trans hc
  intro p q hp
  obtain ⟨_, _, ht₁, ht₂, hb₁, hb₂⟩ := hp
  rcases hchain p.1 p.2 with h | h <;>
    cases diagonal <;> simp [Orbit.bitMatches] at ht₁ ht₂ hb₁ hb₂ <;>
    first | exact hb₁ (h _ ht₁) | exact hb₂ (h _ ht₂) | exact ht₁ (h _ hb₁) | exact ht₂ (h _ hb₂)

end CornerRemoval.Identity
