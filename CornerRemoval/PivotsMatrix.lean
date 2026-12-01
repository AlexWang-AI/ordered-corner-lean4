import CornerRemoval.Basic
import CornerRemoval.Pivots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Matrix interfaces for the marked pivot reduction and heavy row truncation. -/

namespace CornerRemoval

open Finset OrderedCorner.Pivot

variable {r n : ℕ}

/-- Compact indices count only nonempty pivot classes. -/
private theorem label_classes (g : Fin r → Finset (Fin n)) (A : Rect r n)
    (mono : ∀ i w c d, c ∈ g w → d ∈ g w → c ≤ d → A i c → A i d)
    (used : ∀ i c, A i c → ∃ w, c ∈ g w) :
    ∃ group : Fin n → Option (Fin (active g).card),
      (∀ c, group c = none → ∀ i, ¬ A i c) ∧
      (∀ c d, c ≤ d → group c = group d → ∀ i, A i c → A i d) := by
  classical
  let num : ↥(active g) ≃ Fin (active g).card := Fintype.equivFinOfCardEq (by simp)
  let owner (c : Fin n) := ∃ w : ↥(active g), c ∈ g w
  let group (c : Fin n) := if h : owner c then some (num (Classical.choose h)) else none
  have occupied {i c} (ha : A i c) : owner c := by
    obtain ⟨w, hw⟩ := used i c ha
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ _, ⟨c,hw⟩⟩⟩, hw⟩
  refine ⟨group, ?_, ?_⟩
  · intro c hn i ha
    simp [group, occupied ha] at hn
  · intro c d hcd heq i ha
    have hc := occupied ha
    by_cases hd : owner d
    · have hw : Classical.choose hc = Classical.choose hd := by
        apply num.injective
        simpa [group, hc, hd] using heq
      exact mono i (Classical.choose hc).val c d (Classical.choose_spec hc)
        (hw ▸ Classical.choose_spec hd) hcd ha
    · simp [group, hc, hd] at heq

/-- The finite matrix form of the marked pivot lemma. -/
theorem pivot_repair (M : Rect r n) (T : Finset (Cell r n))
    (K : Fin r → Fin r → Finset (Fin n)) (s h : ℕ) (hs : 0 < s)
    (hcov : PairCover M T K)
    (hcost : ∀ w, ∑ i ∈ univ.filter (fun i => i < w), (K i w).card ≤ h) :
    ∃ (m : ℕ) (group : Fin n → Option (Fin m)) (A : Rect r n) (E : Finset (Cell r n)),
      m*s ≤ n ∧
      (∀ c, group c = none → ∀ i, ¬ A i c) ∧
      (∀ c d, c ≤ d → group c = group d → ∀ i, A i c → A i d) ∧
      Disjoint T E ∧ E.card ≤ m*h ∧ cost M A ≤ T.card + E.card + r*(s-1) ∧
      ∀ p q, IsCopy A p q →
        (∀ i, i=p.1 ∨ i=p.2 → ∀ c, c=q.1 ∨ c=q.2 → (i,c) ∉ T ∧ (i,c) ∉ E) →
        IsCopy M p q := by
  classical
  obtain ⟨g, A, E, pack, _, mono, used, hdis, he, hdist, keep⟩ :=
    marked_pivot_reduction M T K s h hs hcov hcost
  obtain ⟨group, blank, nested⟩ := label_classes g A mono used
  have hsym : mismatches M A = changes A M := by
    ext z
    simp [changes, iff_comm]
  refine ⟨_,group,A,E,by simpa using pack,blank,nested,hdis,he,?_,?_⟩
  · simpa [cost,hsym] using hdist
  · intro p q
    exact keep p.1 p.2 q.1 q.2

/-- Delete the indicated rows by replacing their entries with zeros. -/
def zeroRows (M : Rect r n) (D : Finset (Fin r)) : Rect r n := fun i c => i ∉ D ∧ M i c

theorem zeroRows_cost (M : Rect r n) (D : Finset (Fin r)) :
    cost M (zeroRows M D) ≤ D.card*n := by
  classical
  have hs : mismatches M (zeroRows M D) ⊆ D ×ˢ univ := by
    rintro ⟨i,c⟩ hm
    by_cases hi : i ∈ D
    · exact mem_product.mpr ⟨hi, mem_univ _⟩
    · exact (mem_mismatches.mp hm (by simp [zeroRows,hi])).elim
  simpa [cost] using Finset.card_le_card hs

theorem zeroRows_inherit {M : Rect r n} {D : Finset (Fin r)} {p q}
    (h : IsCopy (zeroRows M D) p q) : IsCopy M p q := by
  obtain ⟨hij,hcd,⟨hi,hic⟩,hid,⟨_,hjc⟩,⟨_,hjd⟩⟩ := h
  exact ⟨hij,hcd,hic,fun hb => hid ⟨hi,hb⟩,hjc,hjd⟩

def rowBurden (K : Pair r → Finset (Fin n)) (w : Fin r) : ℕ :=
  ∑ i ∈ univ.filter (fun i => i < w), (K (i,w)).card

def heavyRows (K : Pair r → Finset (Fin n)) (h : ℕ) : Finset (Fin r) :=
  univ.filter fun w => h < rowBurden K w

theorem heavyRows_count (K : Pair r → Finset (Fin n)) (h : ℕ) :
    (heavyRows K h).card * (h+1) ≤ ∑ p, (K p).card := by
  classical
  calc
    _ = ∑ _w ∈ heavyRows K h, (h+1) := by simp
    _ ≤ ∑ w ∈ heavyRows K h, rowBurden K w :=
      sum_le_sum fun w hw => (mem_filter.mp hw).2
    _ ≤ ∑ w, rowBurden K w := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ ≤ ∑ w, ∑ i, (K (i,w)).card := by
      apply sum_le_sum
      intro w _
      exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ p, (K p).card := by
      simpa using (sum_product_right (univ : Finset (Fin r)) univ (fun p => (K p).card)).symm

def survivingCover (K : Pair r → Finset (Fin n)) (D : Finset (Fin r))
    (i w : Fin r) : Finset (Fin n) := if i ∈ D ∨ w ∈ D then ∅ else K (i,w)

theorem survivingCover_cost (K : Pair r → Finset (Fin n)) (h : ℕ) (w : Fin r) :
    ∑ i ∈ univ.filter (fun i => i < w), (survivingCover K (heavyRows K h) i w).card ≤ h := by
  classical
  by_cases hw : w ∈ heavyRows K h
  · simp [survivingCover,hw]
  · have hh : rowBurden K w ≤ h := le_of_not_gt fun hlt => hw (mem_filter.mpr ⟨mem_univ _,hlt⟩)
    apply le_trans _ hh
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ heavyRows K h <;> simp [survivingCover,hi,hw]

theorem survivingCover_ok (M : Rect r n) (K : Pair r → Finset (Fin n)) (D : Finset (Fin r))
    (meet : ∀ p q, IsCopy M p q → q.1 ∈ K p ∨ q.2 ∈ K p) :
    PairCover (zeroRows M D) ∅ (survivingCover K D) := by
  intro i w hiw c d hcd hc hd _ _ hkc hkd hbit
  obtain ⟨hi,hic⟩ := hbit
  obtain ⟨⟨hw,hwc⟩,_⟩ := mem_liveColumns.mp hc
  obtain ⟨⟨_,hwd⟩,_⟩ := mem_liveColumns.mp hd
  refine ⟨hi, ?_⟩
  by_contra hzero
  have hlt : c < d := lt_of_le_of_ne hcd (fun e => hzero (e ▸ hic))
  have hh := meet (i,w) (c,d) ⟨hiw,hlt,hic,hzero,hwc,hwd⟩
  simp only [survivingCover,hi,hw,or_self,if_false] at hkc hkd
  exact hh.elim hkc hkd

end CornerRemoval
