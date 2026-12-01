import CornerRemoval.Basic
import CornerRemoval.Interpolation

/-! Apply staircase interpolation to a finite matrix after removing specified
rows and return those rows as zeros at their original indices. -/

namespace CornerRemoval
open OrderedCorner
open Finset

variable {r n m : ℕ}

private def survivingColumn (A : Rect r n) (D : Finset (Fin r)) (c : Fin n) : Column :=
  fun t => ∃ i : Fin r, i.val = t ∧ i ∉ D ∧ A i c

@[simp] private theorem surviving_iff (A : Rect r n) (D : Finset (Fin r)) (i : Fin r) (c : Fin n) :
    survivingColumn A D c i.val ↔ i ∉ D ∧ A i c := by
  exact ⟨fun ⟨j, e, h⟩ => Fin.ext e ▸ h, fun h => ⟨i, rfl, h⟩⟩

/-- If all copies on anchors meet discarded rows, all classes have gap length
at most `g`, and the original matrix is nested within each class, then a
global free repair changes at most `|D| n + r m g` entries. -/
theorem repair_from_anchor_rows (A : Rect r n) (group : ClassMap n m)
    (K : Finset (Fin n)) (D : Finset (Fin r)) (g : ℕ)
    (blank : ∀ c, group c = none → ∀ i, ¬ A i c)
    (nested : ∀ a b : Fin n, a ≤ b → group a = group b → ∀ i, A i a → A i b)
    (gaps : GapsBounded group K g)
    (hit : ∀ (p : Pair r) (q : Pair n), IsCopy A p q → q.1 ∈ K → q.2 ∈ K →
      p.1 ∈ D ∨ p.2 ∈ D) :
    ∃ B : Rect r n, Free B ∧ (∀ i ∈ D, ∀ c, ¬ B i c) ∧
      (∀ i ∉ D, ∀ c ∈ K, B i c ↔ A i c) ∧ cost A B ≤ D.card * n + r * (m * g) := by
  classical
  let C := survivingColumn A D
  have hclass : NestedClasses group C := by
    constructor
    · rintro c hc _ ⟨i, _, _, h⟩
      exact blank c hc i h
    · rintro a b hab he _ ⟨i,e,hi,h⟩
      exact ⟨i,e,hi,nested a b hab he i h⟩
  have hcolumns : CornerFree (selectedColumns C K (List.finRange n)) := by
    apply List.pairwise_map.mpr
    have hord : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simpa using hab
    apply (hord.filter (fun c => decide (c ∈ K))).imp_of_mem
    intro a b ha hb hab t u htu ha₁ ha₂ hb₂
    have hak : a ∈ K := of_decide_eq_true (List.mem_filter.mp ha).2
    have hbk : b ∈ K := of_decide_eq_true (List.mem_filter.mp hb).2
    obtain ⟨i, rfl, hi, hia⟩ := ha₁
    obtain ⟨j, rfl, hj, hja⟩ := ha₂
    have hjb := ((surviving_iff A D j b).mp hb₂).2
    apply (surviving_iff A D i b).mpr
    refine ⟨hi, ?_⟩
    by_contra hn
    exact (hit (i,j) (a,b) ⟨htu, hab, hia, hn, hja, hjb⟩ hak hbk).elim hi hj
  obtain ⟨F,hf,hb,hcost⟩ := staircase_interpolation group C K hclass g gaps hcolumns
  let B : Rect r n := fun i c => i ∉ D ∧ F c i.val
  have hof (a b : Fin n) (hab : a < b) : Obeys (F a) (F b) := by
    have hp := List.pairwise_map.mp hf
    rw [List.pairwise_iff_getElem] at hp
    have h := hp a.val b.val (by simp) (by simp) hab
    simpa using h
  have hfree : Free B := by
    rintro ⟨i,j⟩ ⟨a,b⟩ ⟨hij, hab, ⟨hi,hia⟩, hib, ⟨_,hja⟩, ⟨_,hjb⟩⟩
    exact hib ⟨hi,hof a b hab hij hia hja hjb⟩
  refine ⟨B, hfree, fun i hi c h => h.1 hi, ?_, ?_⟩
  · intro i hi c hc
    simp [B, hi, (hb c).fixed hc, C]
  · let sites (i : Fin r) : Finset (Cell r n) :=
      (editColumns C F i.val).image fun c => (i,c)
    have hsub : mismatches A B ⊆ (D ×ˢ (univ : Finset (Fin n))) ∪ univ.biUnion sites := by
      rintro ⟨i,c⟩ hx
      by_cases hi : i ∈ D
      · exact mem_union_left _ (mem_product.mpr ⟨hi,mem_univ c⟩)
      · apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨i, mem_univ _, mem_image.mpr ⟨c, ?_, rfl⟩⟩
        apply mem_editColumns.mpr
        simpa [C,B,hi] using mem_mismatches.mp hx
    have hsites (i : Fin r) : (sites i).card ≤ m * g :=
      Finset.card_image_le.trans (hcost i.val)
    calc cost A B ≤ _ := card_le_card hsub
         _ ≤ _ := card_union_le ..
         _ ≤ D.card * n + r * (m*g) := by
          simp only [card_product, card_univ, Fintype.card_fin]
          apply Nat.add_le_add_left
          simpa using (card_biUnion_le_card_mul univ sites (m*g) (fun i _ => hsites i))

end CornerRemoval
