import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.SplitIfs

/-! The bottom-to-top marked-pivot reduction for the ordered corner.
The witnesses for the row-pair deletion costs are kept explicit. -/

namespace OrderedCorner.Pivot

open Finset

variable {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

/-- A live one with no class whose pivot is at or below its row is erased. -/
def missed (live g : I → Finset J) (i : I) : Finset J :=
  (live i).filter fun c => ∀ w, i ≤ w → c ∉ g w

/-- The two properties of the backward greedy scan: all classes have at
least s elements, but fewer than s live ones per row have no eligible class. -/
theorem allocate (live : I → Finset J) (s : ℕ) (hs : 0 < s) :
    ∃ g : I → Finset J,
      (∀ i, g i ⊆ live i) ∧
      (∀ i j, i ≠ j → Disjoint (g i) (g j)) ∧
      (∀ i, g i = ∅ ∨ s ≤ (g i).card) ∧
      ∀ i, (missed live g i).card < s := by
  classical
  suffices aux : ∀ S : Finset I, ∃ g : I → Finset J,
      (∀ i ∉ S, g i = ∅) ∧
      (∀ i, g i ⊆ live i) ∧
      (∀ i j, i ≠ j → Disjoint (g i) (g j)) ∧
      (∀ i, g i = ∅ ∨ s ≤ (g i).card) ∧
      ∀ i ∈ S, (missed live g i).card < s by
    obtain ⟨g, -, hg, hd, hsize, hm⟩ := aux univ
    exact ⟨g, hg, hd, hsize, fun i => hm i (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on_min with
  | empty =>
    exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp, by simp⟩
  | insert w S hmin ih =>
    obtain ⟨g, hout, hsub, hdis, hsize, hmiss⟩ := ih
    have hw : w ∉ S := fun hh => (lt_irrefl w) (hmin w hh)
    have hgw := hout w hw
    let cand := (live w) \ (S.biUnion g)
    let chosen : Finset J := if s ≤ cand.card then cand else ∅
    let g' : I → Finset J := Function.update g w chosen
    have hchosen : chosen ⊆ cand := by
      dsimp [chosen]; split_ifs <;> simp
    have hext (i : I) : g i ⊆ g' i := by
      by_cases h : i = w
      · subst i; simp [hgw]
      · simp [g', Function.update_of_ne h]
    have avoid (i : I) (hi : i ≠ w) : Disjoint chosen (g i) := by
      apply Finset.disjoint_left.mpr
      intro c hc hc'
      have hSi : i ∈ S := by
        by_contra h
        simpa [hout i h] using hc'
      exact (Finset.mem_sdiff.mp (hchosen hc)).2
        (Finset.mem_biUnion.mpr ⟨i, hSi, hc'⟩)
    refine ⟨g', ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hiw : i ≠ w := fun h => hi (h ▸ Finset.mem_insert_self w S)
      have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
      simpa [g', Function.update_of_ne hiw] using hout i hiS
    · intro i
      by_cases hi : i = w
      · subst i; simpa [g'] using hchosen.trans (Finset.sdiff_subset : cand ⊆ live w)
      · simpa [g', Function.update_of_ne hi] using hsub i
    · intro i j hij
      by_cases hi : i = w
      · subst i
        simpa [g', Function.update_of_ne (Ne.symm hij)] using avoid j (Ne.symm hij)
      · by_cases hj : j = w
        · subst j; simpa [g', Function.update_of_ne hi] using (avoid i hi).symm
        · simpa [g', Function.update_of_ne hi, Function.update_of_ne hj] using hdis i j hij
    · intro i; by_cases hi : i = w
      · subst i; by_cases h : s ≤ cand.card <;> simp [g', chosen, h]
      · simpa [g', Function.update_of_ne hi] using hsize i
    · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
      · have hcover : missed live g' i ⊆ cand := by
          intro c hc
          obtain ⟨hl, hn⟩ := Finset.mem_filter.mp hc
          refine Finset.mem_sdiff.mpr ⟨hl, ?_⟩
          rintro h
          obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp h
          exact hn j (hmin j hj).le (hext j hcj)
        by_cases h : s ≤ cand.card
        · have hm : missed live g' i = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro c hc
            exact (Finset.mem_filter.mp hc).2 i le_rfl (by simpa [g', chosen, h] using hcover hc)
          simpa [hm] using hs
        · exact lt_of_le_of_lt (Finset.card_le_card hcover) (Nat.lt_of_not_ge h)
      · apply lt_of_le_of_lt _ (hmiss i hi)
        apply Finset.card_le_card
        intro c hc
        obtain ⟨hl, hn⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨hl, fun j hij hcg => hn j hij (hext j hcg)⟩

/-- The pattern on two ordered rows and two ordered columns. -/
def CornerAt (B : I → J → Prop) (i j : I) (c d : J) : Prop :=
  i < j ∧ c < d ∧ B i c ∧ ¬B i d ∧ B j c ∧ B j d

/-- The cell at a pivot is available only if it is an unmarked one. -/
noncomputable def liveColumns (B : I → J → Prop) (T : Finset (I × J)) (i : I) : Finset J := by
  classical
  exact univ.filter fun c => B i c ∧ (i,c) ∉ T

@[simp] theorem mem_liveColumns {B : I → J → Prop} {T : Finset (I × J)} {i : I} {c : J} :
    c ∈ liveColumns B T i ↔ B i c ∧ (i,c) ∉ T := by
  classical
  simp [liveColumns]

/-- K(i,w) meets all inversions among columns eligible for this pair. -/
def PairCover (B : I → J → Prop) (T : Finset (I × J)) (K : I → I → Finset J) : Prop :=
  ∀ i w, i < w → ∀ c d, c ≤ d →
    c ∈ liveColumns B T w → d ∈ liveColumns B T w →
    (i,c) ∉ T → (i,d) ∉ T → c ∉ K i w → d ∉ K i w → B i c → B i d

/-- Extend unmarked, uncovered bits to a final segment of a column class. -/
def draft (B : I → J → Prop) (T : Finset (I × J)) (K : I → I → Finset J)
    (g : I → Finset J) (i : I) (c : J) : Prop :=
  ∃ w, c ∈ g w ∧ i ≤ w ∧ (i = w ∨
    ∃ a, a ∈ g w ∧ a ≤ c ∧ B i a ∧ (i,a) ∉ T ∧ a ∉ K i w)

theorem draft_mono {B : I → J → Prop} {T : Finset (I × J)} {K : I → I → Finset J}
    {g : I → Finset J} (hd : ∀ p q, p ≠ q → Disjoint (g p) (g q))
    {w i : I} {c d : J} (hc : c ∈ g w) (hd' : d ∈ g w) (hcd : c ≤ d) :
    draft B T K g i c → draft B T K g i d := by
  rintro ⟨p, hcp, hip, hx⟩
  have hpw : p = w := by
    by_contra hh
    exact Finset.disjoint_left.mp (hd p w hh) hcp hc
  subst p
  refine ⟨w, hd', hip, ?_⟩
  rcases hx with he | ⟨a, ha, hac, hbit, hmark, hcov⟩
  · exact Or.inl he
  · exact Or.inr ⟨a, ha, hac.trans hcd, hbit, hmark, hcov⟩

/-- An exceptional cell is an unmarked row-pair cover entry at an active pivot. -/
noncomputable def exceptions (T : Finset (I × J)) (K : I → I → Finset J)
    (g : I → Finset J) : Finset (I × J) := by
  classical
  exact (univ.filter fun z : I × J =>
    ∃ w, (g w).Nonempty ∧ z.1 < w ∧ z.2 ∈ K z.1 w) \ T

theorem pair_uncovered {T : Finset (I × J)} {K : I → I → Finset J} {g : I → Finset J}
    {i w : I} {c : J} (hc : c ∈ g w) (hiw : i < w)
    (ht : (i,c) ∉ T) (he : (i,c) ∉ exceptions T K g) : c ∉ K i w := by
  classical
  intro hcov
  apply he
  apply Finset.mem_sdiff.mpr
  exact ⟨Finset.mem_filter.mpr ⟨mem_univ _, ⟨w, ⟨c,hc⟩, hiw, hcov⟩⟩, ht⟩

/-- Above the base of a class, unmarked, nonexceptional entries are unchanged. -/
theorem draft_agrees {B : I → J → Prop} {T : Finset (I × J)} {K : I → I → Finset J}
    {g : I → Finset J} (hcov : PairCover B T K)
    (hsub : ∀ i, g i ⊆ liveColumns B T i)
    (hd : ∀ p q, p ≠ q → Disjoint (g p) (g q))
    {i w : I} {c : J} (hiw : i ≤ w) (hc : c ∈ g w)
    (ht : (i,c) ∉ T) (he : (i,c) ∉ exceptions T K g) :
    draft B T K g i c ↔ B i c := by
  by_cases hi : i = w
  · subst i
    exact ⟨fun _ => (mem_liveColumns.mp (hsub w hc)).1, fun _ => ⟨w,hc,le_rfl,Or.inl rfl⟩⟩
  have hlt := lt_of_le_of_ne hiw hi
  have hk := pair_uncovered hc hlt ht he
  constructor
  · rintro ⟨p,hpc,_,hp⟩
    have hpw : p = w := by
      by_contra hh
      exact Finset.disjoint_left.mp (hd p w hh) hpc hc
    subst p
    rcases hp with hp | ⟨a,ha,hac,hbit,hmark,hk'⟩
    · exact (hi hp).elim
    · exact hcov i w hlt a c hac (hsub w ha) (hsub w hc) hmark ht hk' hk hbit
  · exact fun hbit => ⟨w,hc,hiw,Or.inr ⟨c,hc,le_rfl,hbit,ht,hk⟩⟩

/-- Every corner outside the two defect sets existed in the original matrix.
The new upper-right zero is tested using the lower-right one to locate its class. -/
theorem inherit_corner {B : I → J → Prop} {T : Finset (I × J)} {K : I → I → Finset J}
    {g : I → Finset J} (hcov : PairCover B T K)
    (hsub : ∀ i, g i ⊆ liveColumns B T i)
    (hd : ∀ p q, p ≠ q → Disjoint (g p) (g q))
    {i j : I} {c d : J}
    (h : CornerAt (draft B T K g) i j c d)
    (clean : ∀ p, p = i ∨ p = j → ∀ q, q = c ∨ q = d →
      (p,q) ∉ T ∧ (p,q) ∉ exceptions T K g) : CornerAt B i j c d := by
  obtain ⟨hij,hcd,hic,hid,hjc,hjd⟩ := h
  obtain ⟨w,hcw,hjw,_⟩ := show draft B T K g j c from hjc
  obtain ⟨v,hdv,hjv,_⟩ := show draft B T K g j d from hjd
  have hic' := clean i (Or.inl rfl) c (Or.inl rfl)
  have hid' := clean i (Or.inl rfl) d (Or.inr rfl)
  have hjc' := clean j (Or.inr rfl) c (Or.inl rfl)
  have hjd' := clean j (Or.inr rfl) d (Or.inr rfl)
  refine ⟨hij,hcd,(draft_agrees hcov hsub hd (hij.le.trans hjw) hcw hic'.1 hic'.2).mp hic,
    fun hb => hid ((draft_agrees hcov hsub hd (hij.le.trans hjv) hdv hid'.1 hid'.2).mpr hb),
    ?_, ?_⟩
  · exact (draft_agrees hcov hsub hd hjw hcw hjc'.1 hjc'.2).mp hjc
  · exact (draft_agrees hcov hsub hd hjv hdv hjd'.1 hjd'.2).mp hjd

/-- Index set of the nonempty pivot classes. -/
def active (g : I → Finset J) : Finset I := univ.filter fun w => (g w).Nonempty

theorem packing {g : I → Finset J} {s : ℕ}
    (hd : ∀ p q, p ≠ q → Disjoint (g p) (g q))
    (hsize : ∀ p, g p = ∅ ∨ s ≤ (g p).card) :
    (active g).card * s ≤ Fintype.card J := by
  classical
  have hpair : (active g : Set I).PairwiseDisjoint g :=
    fun p _ q _ hpq => hd p q hpq
  calc
    (active g).card * s = ∑ _w ∈ active g, s := by simp
    _ ≤ ∑ w ∈ active g, (g w).card := by
      apply Finset.sum_le_sum
      intro w hw
      exact (hsize w).resolve_left (Finset.mem_filter.mp hw).2.ne_empty
    _ = ((active g).biUnion g).card := (Finset.card_biUnion hpair).symm
    _ ≤ Fintype.card J := Finset.card_le_univ _

theorem exceptions_disjoint (T : Finset (I × J)) (K : I → I → Finset J)
    (g : I → Finset J) : Disjoint T (exceptions T K g) := by
  classical
  exact Finset.disjoint_left.mpr fun _ ht he => (Finset.mem_sdiff.mp he).2 ht

/-- A union bound over the actual pivots charges at most h exceptional entries apiece. -/
theorem exceptions_card (T : Finset (I × J)) (K : I → I → Finset J)
    (g : I → Finset J) (h : ℕ)
    (hcost : ∀ w, ∑ i ∈ univ.filter (fun i => i < w), (K i w).card ≤ h) :
    (exceptions T K g).card ≤ (active g).card * h := by
  classical
  let rows (w : I) := univ.filter (fun i => i < w)
  let colSet (w i : I) : Finset (I × J) := {i} ×ˢ K i w
  let fiber (w : I) := (rows w).biUnion (colSet w)
  have hsub : exceptions T K g ⊆ (active g).biUnion fiber := by
    rintro ⟨i,c⟩ he
    obtain ⟨w, hw, hiw, hc⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_filter.mpr ⟨mem_univ _, hw⟩, Finset.mem_biUnion.mpr ?_⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hiw⟩, by simpa [colSet] using hc⟩
  have each (w : I) : (fiber w).card ≤ h := by
    calc
      (fiber w).card ≤ ∑ i ∈ rows w, (colSet w i).card := Finset.card_biUnion_le
      _ = ∑ i ∈ rows w, (K i w).card := by simp [colSet]
      _ ≤ h := hcost w
  calc
    (exceptions T K g).card ≤ ((active g).biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ active g, (fiber w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ active g, h := Finset.sum_le_sum fun w _ => each w
    _ = (active g).card * h := by simp

/-- The edit count is the Hamming distance in both directions. -/
noncomputable def changes (A B : I → J → Prop) : Finset (I × J) := by
  classical
  exact univ.filter fun z : I × J => ¬ (A z.1 z.2 ↔ B z.1 z.2)

/-- Unmarked discrepancies outside the pair covers occur only at discarded live ones. -/
theorem edit_cost {B : I → J → Prop} {T : Finset (I × J)} {K : I → I → Finset J}
    {g : I → Finset J} (hcov : PairCover B T K)
    (hsub : ∀ i, g i ⊆ liveColumns B T i)
    (hd : ∀ p q, p ≠ q → Disjoint (g p) (g q))
    {s : ℕ} (hmiss : ∀ i, (missed (liveColumns B T) g i).card < s) :
    (changes (draft B T K g) B).card ≤ T.card + (exceptions T K g).card +
      Fintype.card I * (s-1) := by
  classical
  let lost (i : I) : Finset (I × J) := {i} ×ˢ missed (liveColumns B T) g i
  let E := exceptions T K g
  have hs : changes (draft B T K g) B ⊆ (T ∪ E) ∪ univ.biUnion lost := by
    rintro ⟨i,c⟩ hcell
    have hdiff := (Finset.mem_filter.mp hcell).2
    by_cases ht : (i,c) ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht)
    by_cases he : (i,c) ∈ E
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
    have hn (w : I) (hiw : i ≤ w) : c ∉ g w :=
      fun hc => hdiff (draft_agrees hcov hsub hd hiw hc ht he)
    have hB : B i c := by
      by_contra hzero
      apply hdiff
      constructor
      · rintro ⟨w, hc, hiw, _⟩
        exact (hn w hiw hc).elim
      · exact fun hh => (hzero hh).elim
    have hc : c ∈ missed (liveColumns B T) g i :=
      Finset.mem_filter.mpr ⟨mem_liveColumns.mpr ⟨hB,ht⟩, hn⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, mem_univ _, by simpa [lost] using hc⟩)
  have bound (i : I) : (lost i).card ≤ s-1 := by
    simpa [lost] using Nat.le_sub_one_of_lt (hmiss i)
  have lostBound : (univ.biUnion lost).card ≤ Fintype.card I * (s-1) := by
    calc
      _ ≤ ∑ i, (lost i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : I, (s-1) := Finset.sum_le_sum (fun i _ => bound i)
      _ = _ := by simp
  calc
    _ ≤ ((T ∪ E) ∪ univ.biUnion lost).card := Finset.card_le_card hs
    _ ≤ (T ∪ E).card + (univ.biUnion lost).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (Finset.card_union_le _ _) lostBound

/-- A marked bottom-up pivot reduction. The Hamming bound charges marked and
pair-cover cells once each, and at most s-1 erased ones in every row. -/
theorem marked_pivot_reduction (B : I → J → Prop) (T : Finset (I × J))
    (K : I → I → Finset J) (s h : ℕ) (hs : 0 < s)
    (hcov : PairCover B T K)
    (hcost : ∀ w, ∑ i ∈ univ.filter (fun i => i < w), (K i w).card ≤ h) :
    ∃ (g : I → Finset J) (A : I → J → Prop) (E : Finset (I × J)),
      (active g).card * s ≤ Fintype.card J ∧
      (∀ p q, p ≠ q → Disjoint (g p) (g q)) ∧
      (∀ i w c d, c ∈ g w → d ∈ g w → c ≤ d → A i c → A i d) ∧
      (∀ i c, A i c → ∃ w, c ∈ g w) ∧
      Disjoint T E ∧ E.card ≤ (active g).card * h ∧
      (changes A B).card ≤ T.card + E.card + Fintype.card I * (s-1) ∧
      ∀ i j c d, CornerAt A i j c d →
        (∀ p, p = i ∨ p = j → ∀ q, q = c ∨ q = d → (p,q) ∉ T ∧ (p,q) ∉ E) →
        CornerAt B i j c d := by
  classical
  obtain ⟨g, hsub, hd, hsize, hmiss⟩ := allocate (liveColumns B T) s hs
  refine ⟨g, draft B T K g, exceptions T K g, packing hd hsize, hd,
    fun _ _ _ _ hc hd' hcd => draft_mono hd hc hd' hcd, ?_,
    exceptions_disjoint T K g, exceptions_card T K g h hcost,
    edit_cost hcov hsub hd hmiss, fun _ _ _ _ => inherit_corner hcov hsub hd⟩
  rintro i c ⟨w, hc, _, _⟩
  exact ⟨w, hc⟩

/-- When the marks meet every corner, there are no row-pair inversions to pay for. -/
theorem empty_pairCover_of_hits (B : I → J → Prop) (T : Finset (I × J))
    (hit : ∀ i j c d, CornerAt B i j c d →
      (i,c) ∈ T ∨ (i,d) ∈ T ∨ (j,c) ∈ T ∨ (j,d) ∈ T) :
    PairCover B T (fun _ _ => ∅) := by
  intro i w hiw c d hcd hc hd htc htd _ _ hbit
  by_contra hzero
  have hlt : c < d := lt_of_le_of_ne hcd fun h => hzero (h ▸ hbit)
  obtain ⟨hbc, hwc⟩ := mem_liveColumns.mp hc
  obtain ⟨hbd, hwd⟩ := mem_liveColumns.mp hd
  rcases hit i w c d ⟨hiw,hlt,hbit,hzero,hbc,hbd⟩ with hm | hm | hm | hm
  · exact htc hm
  · exact htd hm
  · exact hwc hm
  · exact hwd hm

end OrderedCorner.Pivot
