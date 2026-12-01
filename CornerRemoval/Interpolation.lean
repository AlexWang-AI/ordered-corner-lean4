import CornerRemoval.ForestInsertion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-! Global interpolation of arbitrarily interleaved nested column classes.
Rows are indexed by natural numbers, so the construction also applies after
restricting to any finite ordered list of surviving rows. -/

namespace OrderedCorner

variable {n m : ℕ}
abbrev ClassMap (n m : ℕ) := Fin n → Option (Fin m)

/-- Columns outside the classes are zero. Within a class supports grow. -/
structure NestedClasses (group : ClassMap n m) (A : Fin n → Column) : Prop where
  zero : ∀ j, group j = none → ∀ r, ¬ A j r
  nested : ∀ {a b}, a ≤ b → group a = group b → ∀ r, A a r → A b r

def selectedColumns (A : Fin n → Column) (K : Finset (Fin n)) (xs : List (Fin n)) :
    List Column := (xs.filter (· ∈ K)).map A

/-- The interpolated bit is between the old bits at any pair of surrounding
same-class anchors. Using all anchors takes care of empty and end gaps. -/
structure AnchorBounds (group : ClassMap n m) (A : Fin n → Column) (K : Finset (Fin n))
    (j : Fin n) (B : Column) : Prop where
  fixed : j ∈ K → B = A j
  lower : ∀ a ∈ K, a ≤ j → group a = group j → ∀ r, A a r → B r
  upper : ∀ a ∈ K, j ≤ a → group j = group a → ∀ r, B r → A a r
  zero : group j = none → ∀ r, ¬ B r

private theorem future_closed {left right : List Column} (h : CornerFree (left ++ right))
    {B : Column} (hb : B ∈ right) : Ideal left B := by
  obtain ⟨_, _, cross⟩ := List.pairwise_append.mp h
  intro i j path
  induction path with
  | refl => exact id
  | tail _ e ih =>
    obtain ⟨hlt,A,hA,hu,hv⟩ := e
    exact fun h' => ih (cross A hA B hb hlt hu hv h')

/-- Sweep the missing columns; the anchor suffix is kept in the invariant, so
inserting a column certifies all interactions with later anchors at once. -/
private theorem sweep (group : ClassMap n m) (A : Fin n → Column) (K : Finset (Fin n))
    (st : NestedClasses group A) (xs : List (Fin n)) (ord : xs.Pairwise (· < ·))
    (left : List Column) (free : CornerFree (left ++ selectedColumns A K xs))
    (covered : ∀ a ∈ K, A a ∈ left ∨ a ∈ xs)
    (future : ∀ j ∈ xs, ∀ a ∈ K, j < a → a ∈ xs) :
    ∃ F : Fin n → Column, CornerFree (left ++ xs.map F) ∧
      ∀ j ∈ xs, AnchorBounds group A K j (F j) := by
  classical
  induction xs generalizing left with
  | nil => exact ⟨A, by simpa [selectedColumns] using free, by simp⟩
  | cons j xs ih =>
    obtain ⟨ho, htail⟩ := List.pairwise_cons.mp ord
    have hbefore (a : Fin n) (ha : a ∈ K) (h : a < j) : A a ∈ left := by
      rcases covered a ha with hp | hr
      · exact hp
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact (lt_irrefl _ h).elim
        · exact (lt_asymm h (ho a hr)).elim
    have hafter (a : Fin n) (ha : a ∈ K) (h : j < a) : A a ∈ selectedColumns A K xs := by
      have hmem := future j (by simp) a ha h
      have htailmem : a ∈ xs := (List.mem_cons.mp hmem).resolve_left (ne_of_gt h)
      exact List.mem_map.mpr ⟨a, by simp [htailmem, ha], rfl⟩
    have step : ∃ B : Column, AnchorBounds group A K j B ∧
        CornerFree ((left ++ [B]) ++ selectedColumns A K xs) := by
      by_cases hj : j ∈ K
      · refine ⟨A j, ⟨fun _ => rfl, ?_, ?_, st.zero j⟩, ?_⟩
        · exact fun _ _ h e => st.nested h e
        · exact fun _ _ h e => st.nested h e
        · simpa [selectedColumns, hj, List.append_assoc] using free
      · let low : Column := fun r => ∃ a ∈ K, a < j ∧ group a = group j ∧ A a r
        have chain : Chain left low := by
          rintro r q ⟨a, ha, haj, ea, hr⟩ ⟨b, hb, hbj, eb, hq⟩
          rcases le_total a b with h | h
          · exact support_chain (hbefore b hb hbj) (st.nested h (ea.trans eb.symm) r hr) hq
          · exact support_chain (hbefore a ha haj) hr (st.nested h (eb.trans ea.symm) q hq)
        have hfree : CornerFree (left ++ selectedColumns A K xs) := by
          simpa [selectedColumns, hj] using free
        obtain ⟨hf, _⟩ := insert_chain_closure hfree chain
        refine ⟨down left low, ⟨fun h => (hj h).elim, ?_, ?_, ?_⟩, ?_⟩
        · intro a ha hle he r hbit
          exact ⟨r, ⟨a, ha, lt_of_le_of_ne hle (fun h => hj (h ▸ ha)), he, hbit⟩, .refl⟩
        · rintro a ha hle he r ⟨q, ⟨b, hb, hbj, eb, hbit⟩, hreach⟩
          have hja : j < a := lt_of_le_of_ne hle (fun h => hj (h.symm ▸ ha))
          exact future_closed hfree (hafter a ha hja) hreach
            (st.nested (hbj.le.trans hle) (eb.trans he) q hbit)
        · rintro he r ⟨q, ⟨b, _, _, eb, hbit⟩, _⟩
          exact st.zero b (eb.trans he) q hbit
        · simpa [List.append_assoc] using hf
    obtain ⟨B,hB,hfree⟩ := step
    have hcov : ∀ a ∈ K, A a ∈ left ++ [B] ∨ a ∈ xs := by
      intro a ha
      rcases covered a ha with hc | hc
      · exact Or.inl (List.mem_append_left _ hc)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inl (by simp [hB.fixed ha])
        · exact Or.inr hc
    have hfut : ∀ c ∈ xs, ∀ a ∈ K, c < a → a ∈ xs := by
      intro c hc a ha hca
      have hmem := future c (by simp [hc]) a ha hca
      exact (List.mem_cons.mp hmem).resolve_left (ne_of_gt ((ho c hc).trans hca))
    obtain ⟨F, hF, hgood⟩ := ih htail (left ++ [B]) hfree hcov hfut
    let G := Function.update F j B
    have hGj : G j = B := by simp [G]
    have hGc (c : Fin n) (hc : c ∈ xs) : G c = F c :=
      Function.update_of_ne (ne_of_gt (ho c hc)) ..
    have hmap : xs.map G = xs.map F := List.map_congr_left hGc
    refine ⟨G, ?_, ?_⟩
    · simpa [hGj, hmap, List.append_assoc] using hF
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simpa [hGj] using hB
      · simpa [hGc c hc] using hgood c hc

/-- All missing columns are filled, with no corner in the full matrix and
the required support bounds at every position. -/
theorem exists_interpolation (group : ClassMap n m) (A : Fin n → Column)
    (K : Finset (Fin n)) (st : NestedClasses group A)
    (free : CornerFree (selectedColumns A K (List.finRange n))) :
    ∃ F : Fin n → Column, CornerFree ((List.finRange n).map F) ∧
      ∀ j, AnchorBounds group A K j (F j) := by
  have ord : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hij
  obtain ⟨F, hf, hb⟩ := sweep group A K st (List.finRange n) ord []
    (by simpa using free) (fun a _ => Or.inr (List.mem_finRange a))
    (fun _ _ a _ _ => List.mem_finRange a)
  exact ⟨F, by simpa using hf, fun j => hb j (List.mem_finRange j)⟩

/-- Positions of class `k` in a closed interval of the original column order. -/
def classInterval (group : ClassMap n m) (k : Fin m) (lo hi : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => group j = some k ∧ lo ≤ j ∧ j ≤ hi

/-- Every consecutive anchor-free interval in each class contains at most
`g` columns of that class, including initial and terminal intervals. -/
def GapsBounded (group : ClassMap n m) (K : Finset (Fin n)) (g : ℕ) : Prop :=
  ∀ k lo hi, (∀ j ∈ classInterval group k lo hi, j ∉ K) →
    (classInterval group k lo hi).card ≤ g

noncomputable def editColumns (A F : Fin n → Column) (r : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ¬ (A j r ↔ F j r)

@[simp] theorem mem_editColumns {A F : Fin n → Column} {r : ℕ} {j : Fin n} :
    j ∈ editColumns A F r ↔ ¬ (A j r ↔ F j r) := by classical simp [editColumns]

/-- All errors of a row within a single class lie inside one anchor-free
interval. A change at its first column forces any later anchor to be one;
a change at its last forces every earlier anchor to be zero. -/
theorem interpolation_edit_bound (group : ClassMap n m) (A F : Fin n → Column)
    (K : Finset (Fin n)) (st : NestedClasses group A)
    (hb : ∀ j, AnchorBounds group A K j (F j)) (g : ℕ)
    (hg : GapsBounded group K g) (r : ℕ) : (editColumns A F r).card ≤ m * g := by
  classical
  let part (k : Fin m) := (editColumns A F r).filter fun j => group j = some k
  have hkbound (k : Fin m) : (part k).card ≤ g := by
    by_cases he : (part k).Nonempty
    · let lo := (part k).min' he
      let hi := (part k).max' he
      have hlow := Finset.mem_filter.mp ((part k).min'_mem he)
      have hhigh := Finset.mem_filter.mp ((part k).max'_mem he)
      have hsub : part k ⊆ classInterval group k lo hi := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2,
          (part k).min'_le j hj, (part k).le_max' j hj⟩
      refine (Finset.card_le_card hsub).trans (hg k lo hi ?_)
      intro a ha hak
      obtain ⟨_, ea, hla, hah⟩ := Finset.mem_filter.mp ha
      have e₁ : group lo = group a := hlow.2.trans ea.symm
      have e₂ : group a = group hi := ea.trans hhigh.2.symm
      have haOn : A a r := by
        by_contra h
        exact (mem_editColumns.mp hlow.1) (iff_of_false
          (fun h' => h (st.nested hla e₁ r h')) (fun h' => h ((hb lo).upper a hak hla e₁ r h')))
      exact (mem_editColumns.mp hhigh.1)
        (iff_of_true (st.nested hah e₂ r haOn) ((hb hi).lower a hak hah e₂ r haOn))
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hcover : editColumns A F r ⊆ Finset.univ.biUnion part := by
    intro j hj
    cases e : group j with
    | none => exact ((mem_editColumns.mp hj) (iff_of_false (st.zero j e r) ((hb j).zero e r))).elim
    | some k => exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hj, e⟩⟩
  exact (Finset.card_le_card hcover).trans (by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ part g (fun k _ => hkbound k))

/-- Staircase interpolation for any interleaving of the classes, with both
directions of edit charged and the sharp row-cost bound from the manuscript. -/
theorem staircase_interpolation (group : ClassMap n m) (A : Fin n → Column)
    (K : Finset (Fin n)) (st : NestedClasses group A) (g : ℕ)
    (hg : GapsBounded group K g) (free : CornerFree (selectedColumns A K (List.finRange n))) :
    ∃ F : Fin n → Column, CornerFree ((List.finRange n).map F) ∧
      (∀ j, AnchorBounds group A K j (F j)) ∧ ∀ r, (editColumns A F r).card ≤ m * g := by
  obtain ⟨F, hf, hb⟩ := exists_interpolation group A K st free
  exact ⟨F, hf, hb, interpolation_edit_bound group A F K st hb g hg⟩

end OrderedCorner
