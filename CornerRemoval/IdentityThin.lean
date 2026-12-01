import CornerRemoval.CornerOrbit
import CornerRemoval.SamplingClasses

/-! Sample rows of a matrix with inclusion-sorted contiguous row blocks.
Repeating the preceding sampled support in its block creates no disagreement
without a witness in a sampled row. -/
namespace CornerRemoval.Identity

open Finset OrderedCorner

variable {n k g : ℕ}

theorem thin_sorted_blocks (A : Rect n n) (f : Fin n → Fin k) (hf : Monotone f)
    (sorted : ∀ i j, i ≤ j → f i = f j → ∀ c, A i c → A j c)
    (V : Pair n → Finset (Fin n))
    (covered : ∀ p q, Orbit.patternCopy Orbit.diagonalRep A p q → q.1 ∈ V p ∨ q.2 ∈ V p)
    (hg : 0 < g) :
    ∃ (H : Rect n n) (D : Finset (Fin n)), Orbit.patternFree Orbit.diagonalRep H ∧
      (∀ i j, i ≤ j → f i = f j → ∀ c, H i c → H j c) ∧
      cost A H ≤ n * (D.card + k * (2*(g-1))) ∧ D.card * g^2 ≤ ∑ p, (V p).card := by
  classical
  let group : ClassMap n k := fun i => some (f i)
  obtain ⟨K, D, gaps, _, hits, hD⟩ := Sampling.block_sample_columns group ∅ V hg
  let C (i : Fin n) : Column := fun t => if h : t < n then A i ⟨t,h⟩ else False
  let F (i : Fin n) : Column := fun t => ∃ a ∈ K, a ≤ i ∧ f a = f i ∧ C a t
  let H : Rect n n := fun i c => c ∉ D ∧ F i c.val
  have atFin (i c : Fin n) : C i c.val ↔ A i c := by simp [C,c.isLt]
  have nested {a b : Fin n} (hab : a ≤ b) (hclass : f a = f b) (t : ℕ) : C a t → C b t := by
    by_cases h : t < n
    · simpa [C,h] using sorted a b hab hclass ⟨t,h⟩
    · simp [C,h]
  have st : NestedClasses group C :=
    ⟨fun _ h => by simp [group] at h, fun hab he => nested hab (Option.some.inj he)⟩
  have bounds (i : Fin n) : AnchorBounds group C K i (F i) := by
    constructor
    · intro hi
      funext t
      apply propext
      exact ⟨fun ⟨_, _, hai, he, ha⟩ => nested hai he t ha,
        fun h => ⟨i,hi,le_rfl,rfl,h⟩⟩
    · intro a ha hai he t ht
      exact ⟨a,ha,hai,Option.some.inj he,ht⟩
    · rintro b _ hib he t ⟨a,_,hai,hea,ht⟩
      exact nested (hai.trans hib) (hea.trans (Option.some.inj he)) t ht
    · intro h
      simp [group] at h
  have hsorted (i j : Fin n) (hij : i ≤ j) (he : f i = f j) (c : Fin n) : H i c → H j c := by
    rintro ⟨hd,a,ha,hai,hea,hbit⟩
    exact ⟨hd,a,ha,hai.trans hij,hea.trans he,hbit⟩
  have hfree : Orbit.patternFree Orbit.diagonalRep H := by
    rintro ⟨i,j⟩ ⟨c,d⟩ hc
    obtain ⟨hij,hcd,hic,hid,hjc,hjd⟩ :
        i < j ∧ c < d ∧ H i c ∧ ¬ H i d ∧ ¬ H j c ∧ H j d := by
      simpa [Orbit.patternCopy,Orbit.diagonalRep,Orbit.bitMatches] using hc
    by_cases he : f i = f j
    · exact hjc (hsorted i j hij.le he c hic)
    obtain ⟨can,a,ha,hai,ea,ac⟩ := hic
    obtain ⟨dan,b,hb,hbj,eb,bd⟩ := hjd
    have hab : a < b := by
      have hfab : f a < f b := by rw [ea,eb]; exact lt_of_le_of_ne (hf hij.le) he
      exact lt_of_not_ge (fun hh => (not_lt_of_ge (hf hh)) hfab)
    have ad : ¬ A a d := fun h => hid ⟨dan,a,ha,hai,ea,(atFin a d).mpr h⟩
    have bc : ¬ A b c := fun h => hjc ⟨can,b,hb,hbj,eb,(atFin b c).mpr h⟩
    have horig : Orbit.patternCopy Orbit.diagonalRep A (a,b) (c,d) := by
      simpa [Orbit.patternCopy,Orbit.diagonalRep,Orbit.bitMatches] using
        And.intro hab ⟨hcd,(atFin a c).mp ac,ad,bc,(atFin b d).mp bd⟩
    exact (covered _ _ horig).elim (fun h => can (hits (a,b) hab ha hb h))
      (fun h => dan (hits (a,b) hab ha hb h))
  refine ⟨H,D,hfree,hsorted,?_,by simpa using hD⟩
  let sites (c : Fin n) : Finset (Cell n n) := (editColumns C F c.val).image fun i => (i,c)
  have per (c : Fin n) : (sites c).card ≤ k * (2*(g-1)) :=
    card_image_le.trans (interpolation_edit_bound group C F K st bounds _ gaps c.val)
  have hsub : mismatches A H ⊆ (univ ×ˢ D) ∪ univ.biUnion sites := by
    rintro ⟨i,c⟩ h
    by_cases hd : c ∈ D
    · exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,hd⟩)
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨c,mem_univ _,mem_image.mpr ⟨i,mem_editColumns.mpr ?_,rfl⟩⟩
      simpa [H,hd,atFin] using mem_mismatches.mp h
  calc cost A H ≤ _ := card_le_card hsub
       _ ≤ _ := card_union_le ..
       _ ≤ n * D.card + n * (k * (2*(g-1))) := by
         simp only [card_product,card_univ,Fintype.card_fin]
         apply Nat.add_le_add_left
         simpa using card_biUnion_le_card_mul univ sites (k*(2*(g-1))) (fun c _ => per c)
       _ = _ := (Nat.mul_add ..).symm

end CornerRemoval.Identity
