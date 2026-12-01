import CornerRemoval.Sampling
import CornerRemoval.SamplingGaps
import CornerRemoval.Interpolation
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-! Realization of block and residue samples in the original column order. -/
namespace CornerRemoval.Sampling

open Finset OrderedCorner

variable {n m L : ℕ}

def members (group : ClassMap n m) (k : Fin m) : Finset (Fin n) :=
  univ.filter (fun c => group c = some k)

private theorem mem_members {group : ClassMap n m} {k : Fin m} {c : Fin n} :
    c ∈ members group k ↔ group c = some k := by simp [members]

private noncomputable abbrev enumeration (group : ClassMap n m) (k : Fin m) :=
  (members group k).orderIsoOfFin rfl

/-- Rank within the given class, extended by zero off that class. -/
noncomputable def rank (group : ClassMap n m) (k : Fin m) (c : Fin n) : ℕ :=
  if h : c ∈ members group k then ((enumeration group k).symm ⟨c, h⟩).val else 0

private theorem rank_eq {group : ClassMap n m} {k : Fin m} {c : Fin n} (h : c ∈ members group k) :
    rank group k c = ((enumeration group k).symm ⟨c,h⟩).val := dif_pos h

private theorem rank_enumerate (group : ClassMap n m) (k : Fin m) (r : Fin (members group k).card) :
    rank group k ((enumeration group k) r).val = r.val := by
  rw [rank_eq ((enumeration group k) r).property]
  exact congrArg Fin.val ((enumeration group k).symm_apply_apply r)

private theorem rank_le_iff {group : ClassMap n m} {k : Fin m} {a b : Fin n}
    (ha : a ∈ members group k) (hb : b ∈ members group k) :
    rank group k a ≤ rank group k b ↔ a ≤ b := by
  rw [rank_eq ha, rank_eq hb]
  exact (enumeration group k).symm.le_iff_le

private theorem rank_lt_size {group : ClassMap n m} {k : Fin m} {c : Fin n}
    (hc : c ∈ members group k) : rank group k c < (members group k).card := by
  rw [rank_eq hc]
  exact ((enumeration group k).symm ⟨c,hc⟩).isLt

/-- An interval of the actual column order cuts out an interval of the
rank order of each class. -/
private theorem gaps_from_ranks (group : ClassMap n m) (K : Finset (Fin n)) (g : ℕ)
    (bound : ∀ k start stop, stop ≤ (members group k).card →
      (∀ r : Fin (members group k).card, start ≤ r.val → r.val < stop →
        ((enumeration group k) r).val ∉ K) → stop - start ≤ g) :
    GapsBounded group K g := by
  intro k lo hi nohit
  let s := classInterval group k lo hi
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := s.min'_mem hs
    have hb : b ∈ s := s.max'_mem hs
    have parts {x : Fin n} (hx : x ∈ s) : x ∈ members group k ∧ lo ≤ x ∧ x ≤ hi :=
      ⟨mem_members.mpr (mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2⟩
    have pa := parts ha
    have pb := parts hb
    let u := rank group k a
    let v := rank group k b + 1
    have cap : v ≤ (members group k).card := rank_lt_size pb.1
    have hgap := bound k u v cap (by
      intro r hur hrv hin
      let x := (enumeration group k) r
      have rex : rank group k x.val = r.val := rank_enumerate group k r
      have left : a ≤ x.val := (rank_le_iff pa.1 x.property).mp (rex ▸ hur)
      have right : x.val ≤ b := (rank_le_iff x.property pb.1).mp (by rw [rex]; exact Nat.le_of_lt_succ hrv)
      apply nohit x.val _ hin
      exact mem_filter.mpr ⟨mem_univ _, mem_members.mp x.property, pa.2.1.trans left, right.trans pb.2.2⟩)
    have hcard := card_le_card_of_injOn (rank group k) (s := s) (t := Ico u v) (by
      intro c hc
      apply mem_Ico.mpr
      exact ⟨(rank_le_iff pa.1 (parts hc).1).mpr (s.min'_le c hc),
        Nat.lt_succ_of_le ((rank_le_iff (parts hc).1 pb.1).mpr (s.le_max' c hc))⟩) (by
      intro c hc d hd he
      exact le_antisymm ((rank_le_iff (parts hc).1 (parts hd).1).mp he.le)
        ((rank_le_iff (parts hd).1 (parts hc).1).mp he.ge))
    exact (hcard.trans (by simpa only [Nat.card_Ico] using hgap))
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hs
    change s.card ≤ g
    simp [hempty]

/-- Unassigned columns use residue zero. Their supports are empty in the
staircase matrix, so allowing them as extra anchors is harmless. -/
noncomputable def columnResidue (group : ClassMap n m) (hL : 0 < L) (c : Fin n) : Fin L :=
  (group c).elim ⟨0, hL⟩ (fun k => ⟨rank group k c % L, Nat.mod_lt _ hL⟩)

private theorem residue_gaps (group : ClassMap n m) (hL : 0 < L) (q : Fin L) :
    GapsBounded group (univ.filter (fun c => q = columnResidue group hL c)) (L-1) := by
  apply gaps_from_ranks
  intro k start stop cap missing
  apply residue_gap hL q
  intro p hlo hhi hres
  let r : Fin (members group k).card := ⟨p, hhi.trans_le cap⟩
  let x := enumeration group k r
  apply missing r hlo hhi
  apply mem_filter.mpr
  refine ⟨mem_univ _, Fin.ext ?_⟩
  have hx : group ((enumeration group k) r).val = some k := mem_members.mp x.property
  simp only [columnResidue, hx, Option.elim_some]
  exact (hres.symm.trans (congrArg (· % L) (rank_enumerate group k r).symm))

private theorem affected_of_hit {I R Ω : Type*} [DecidableEq R] {e : Ω → I → Prop}
    {rows : I → Finset R} {S : Finset I} {i : I} {r : R} {ω : Ω}
    (hi : i ∈ S) (hit : e ω i) (hr : r ∈ rows i) : r ∈ affectedRows S e rows ω := by
  classical
  unfold affectedRows
  exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, hit⟩, hr⟩

/-- A single common residue realizes both the interpolation gap and the
discarded-row budget for the marked transversal. -/
theorem residue_sample_columns (group : ClassMap n m) (T : Finset (Fin n × Fin n)) (hL : 0 < L) :
    ∃ (K D : Finset (Fin n)), GapsBounded group K (L-1) ∧
      (∀ i c, (i,c) ∈ T → c ∈ K → i ∈ D) ∧ D.card * L ≤ T.card := by
  classical
  obtain ⟨q, hq⟩ := exists_good_residue hL T (fun e => columnResidue group hL e.2) Prod.fst
  refine ⟨_, _, residue_gaps group hL q, ?_, hq⟩
  intro i c hT hc
  exact affected_of_hit hT (mem_filter.mp hc).2 (mem_singleton_self _)

private def blockLabel (k : Fin m) (j : ℕ) : Fin m × Fin (n+1) :=
  (k, ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- A column has a sampling site exactly when it belongs to a full block
of its class. The second component of the block label encodes its number. -/
noncomputable def blockSite (group : ClassMap n m) (hL : 0 < L) (c : Fin n) :
    Option ((Fin m × Fin (n+1)) × Fin L) :=
  (group c).bind fun k =>
    let r := rank group k c
    if L * (r/L) + L ≤ (members group k).card then
      some (blockLabel k (r/L), ⟨r%L, Nat.mod_lt _ hL⟩)
    else none

private theorem site_info {group : ClassMap n m} {hL : 0 < L} {c : Fin n}
    {z : (Fin m × Fin (n+1)) × Fin L} (hc : blockSite group hL c = some z) :
    group c = some z.1.1 ∧ rank group z.1.1 c / L = z.1.2.val ∧
      rank group z.1.1 c % L = z.2.val := by
  cases hk : group c with
  | none => simp [blockSite, hk] at hc
  | some k =>
    simp only [blockSite, hk, Option.bind_some] at hc
    split at hc
    next _ =>
      have hz := Option.some.inj hc
      subst z
      have hbound : (members group k).card ≤ n := by simpa using (card_le_univ (members group k))
      have hr := rank_lt_size (mem_members.mpr hk)
      refine ⟨rfl, ?_, rfl⟩
      exact (min_eq_left ((Nat.div_le_self _ _).trans (hr.le.trans hbound))).symm
    next _ => contradiction

private theorem sites_separate {group : ClassMap n m} {hL : 0 < L} {a b : Fin n}
    {z : (Fin m × Fin (n+1)) × Fin L}
    (ha : blockSite group hL a = some z) (hb : blockSite group hL b = some z) : a = b := by
  obtain ⟨ag, ad, am⟩ := site_info ha
  obtain ⟨bg, bd, bm⟩ := site_info hb
  have he : rank group z.1.1 a = rank group z.1.1 b := calc
    _ = rank group z.1.1 a % L + L * (rank group z.1.1 a / L) := (Nat.mod_add_div _ _).symm
    _ = rank group z.1.1 b % L + L * (rank group z.1.1 b / L) := by rw [am, bm, ad, bd]
    _ = _ := Nat.mod_add_div _ _
  exact le_antisymm ((rank_le_iff (mem_members.mpr ag) (mem_members.mpr bg)).mp he.le)
    ((rank_le_iff (mem_members.mpr bg) (mem_members.mpr ag)).mp he.ge)

private theorem block_gaps (group : ClassMap n m) (hL : 0 < L) (ω : Fin m × Fin (n+1) → Fin L) :
    GapsBounded group (univ.filter (fun c => selected ω (blockSite group hL c))) (2*(L-1)) := by
  apply gaps_from_ranks
  intro k start stop cap missing
  apply full_block_gap hL cap (anchor := fun p =>
    ∃ hp : p < (members group k).card, selected ω (blockSite group hL ((enumeration group k) ⟨p,hp⟩).val))
  · intro j hj
    let i := ω (blockLabel k j)
    let r : Fin (members group k).card := ⟨L*j + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) hj⟩
    refine ⟨i, r.isLt, ?_⟩
    let x := (enumeration group k) r
    have hx := mem_members.mp x.property
    have hrank : rank group k x.val = r.val := rank_enumerate group k r
    have hdiv : r.val / L = j := by simp [r, Nat.mul_add_div hL, Nat.div_eq_of_lt i.isLt]
    have hmod : r.val % L = i.val := by simp [r, Nat.mod_eq_of_lt i.isLt]
    change selected ω (blockSite group hL x.val)
    simp only [blockSite, hx, Option.bind_some, hrank, hdiv, hj, if_true, selected]
    apply Fin.ext
    exact hmod.symm
  · rintro p hlo hhi ⟨hp, hsel⟩
    exact missing ⟨p,hp⟩ hlo hhi (mem_filter.mpr ⟨mem_univ _, hsel⟩)

/-- A common sample realizes the classwise deterministic gap bound,
the coverage obligations, and the expected discarded-row cost. -/
theorem block_sample_columns (group : ClassMap n m) (E : Finset (Fin n × Fin n))
    (V : (Fin n × Fin n) → Finset (Fin n)) (hL : 0 < L) :
    ∃ (K D : Finset (Fin n)), GapsBounded group K (2*(L-1)) ∧
      (∀ i c, (i,c) ∈ E → c ∈ K → i ∈ D) ∧
      (∀ q : Fin n × Fin n, q.1 < q.2 → q.1 ∈ K → q.2 ∈ K → V q ⊆ D) ∧
      D.card * L^2 ≤ E.card * L + ∑ q, (V q).card := by
  classical
  let pairs := univ.filter (fun q : Fin n × Fin n => q.1 < q.2)
  obtain ⟨ω, hω⟩ := exists_good_block_sample hL E pairs
    (fun e => blockSite group hL e.2) Prod.fst
    (fun q => blockSite group hL q.1) (fun q => blockSite group hL q.2) V (by
      intro q hq b i h₁ h₂
      exact ne_of_lt (mem_filter.mp hq).2 (sites_separate h₁ h₂))
  refine ⟨_, _, block_gaps group hL ω, ?_, ?_, hω.trans (Nat.add_le_add_left ?_ _)⟩
  · intro i c hE hc
    apply mem_union_left
    exact affected_of_hit hE (mem_filter.mp hc).2 (mem_singleton_self _)
  · intro q hq ha hb i hi
    apply mem_union_right
    exact affected_of_hit (mem_filter.mpr ⟨mem_univ _, hq⟩) ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩ hi
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ pairs) (fun _ _ _ => Nat.zero_le _)

end CornerRemoval.Sampling
