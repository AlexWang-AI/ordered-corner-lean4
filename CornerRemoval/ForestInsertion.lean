import Mathlib.Logic.Relation
import Mathlib.Data.List.Pairwise

/-!
# The local insertion lemma for the ordered binary corner

A column is its support on the naturally ordered rows. A finite matrix embeds
by declaring all rows beyond its last row empty. A list retains column order.
The main theorem is `insert_chain_closure`. Its corollary
`interpolate_sampled_column` applies it to a previously sampled column.
-/

namespace OrderedCorner

abbrev Column := ℕ → Prop

/-- Two columns in this order avoid the corner with zero in the upper right. -/
def Obeys (A B : Column) : Prop :=
  ∀ ⦃i j⦄, i < j → A i → A j → B j → B i

abbrev CornerFree (cols : List Column) := cols.Pairwise Obeys

def Edge (cols : List Column) (i j : ℕ) : Prop :=
  i < j ∧ ∃ A ∈ cols, A i ∧ A j

abbrev Reach (cols : List Column) := Relation.ReflTransGen (Edge cols)

def Chain (cols : List Column) (A : Column) : Prop :=
  ∀ ⦃i j⦄, A i → A j → Reach cols i j ∨ Reach cols j i

def Ideal (cols : List Column) (A : Column) : Prop :=
  ∀ ⦃i j⦄, Reach cols i j → A j → A i

def down (cols : List Column) (A : Column) : Column :=
  fun i => ∃ j, A j ∧ Reach cols i j

private theorem obeys_self (A : Column) : Obeys A A :=
  fun {_ _} _ hi _ _ => hi

private theorem one_order_obeys {cols : List Column} (h : CornerFree cols)
    {A B : Column} (ha : A ∈ cols) (hb : B ∈ cols) :
    Obeys A B ∨ Obeys B A := by
  induction cols with
  | nil => simp at ha
  | cons first rest ih =>
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | haTail
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inl (obeys_self _)
      · exact Or.inl (hfirst _ hbTail)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr (hfirst _ haTail)
      · exact ih hrest haTail hbTail

/-- Earlier neighbors of the same row share the later of their witness columns. -/
theorem earlier_neighbors_adjacent {cols : List Column} (h : CornerFree cols)
    {i j y : ℕ} (hiy : Edge cols i y) (hjy : Edge cols j y) (hij : i < j) :
    Edge cols i j := by
  obtain ⟨hi, A, ha, hai, hay⟩ := hiy
  obtain ⟨hj, B, hb, hbj, hby⟩ := hjy
  rcases one_order_obeys h ha hb with hAB | hBA
  · exact ⟨hij, B, hb, hAB hi hai hay hby, hbj⟩
  · exact ⟨hij, A, ha, hai, hBA hj hbj hby hay⟩

/-- Every principal ideal of a corner-free column list is a chain. -/
theorem ancestors_comparable {cols : List Column} (h : CornerFree cols)
    {i j y : ℕ} (hi : Reach cols i y) (hj : Reach cols j y) :
    Reach cols i j ∨ Reach cols j i := by
  induction y using Nat.strongRecOn generalizing i j with
  | ind y ih =>
    rcases hi.cases_tail with rfl | ⟨p, hip, hpy⟩
    · exact Or.inr hj
    rcases hj.cases_tail with rfl | ⟨q, hjq, hqy⟩
    · exact Or.inl hi
    obtain hpq | rfl | hqp := Nat.lt_trichotomy p q
    · exact ih q hqy.1 (hip.tail (earlier_neighbors_adjacent h hpy hqy hpq)) hjq
    · exact ih p hpy.1 hip hjq
    · exact ih p hpy.1 hip (hjq.tail (earlier_neighbors_adjacent h hqy hpy hqp))

theorem support_chain {cols : List Column} {A : Column} (ha : A ∈ cols) :
    Chain cols A := by
  intro i j hai haj
  obtain h | rfl | h := Nat.lt_trichotomy i j
  · exact Or.inl (.single ⟨h, A, ha, hai, haj⟩)
  · exact Or.inl .refl
  · exact Or.inr (.single ⟨h, A, ha, haj, hai⟩)

private theorem reach_le {cols : List Column} {i j : ℕ} (h : Reach cols i j) :
    i ≤ j := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ e ih => exact Nat.le_trans ih (Nat.le_of_lt e.1)

theorem down_chain {cols : List Column} (h : CornerFree cols)
    {A : Column} (hc : Chain cols A) : Chain cols (down cols A) := by
  rintro i j ⟨p, hap, hip⟩ ⟨q, haq, hjq⟩
  rcases hc hap haq with hpq | hqp
  · exact ancestors_comparable h (hip.trans hpq) hjq
  · exact ancestors_comparable h hip (hjq.trans hqp)

theorem down_ideal {cols : List Column} {A : Column} : Ideal cols (down cols A) := by
  rintro i j hij ⟨p, hap, hjp⟩
  exact ⟨p, hap, hij.trans hjp⟩

private theorem ideal_of_obeys {cols : List Column} {B : Column}
    (h : ∀ A ∈ cols, Obeys A B) : Ideal cols B := by
  intro i j hij
  induction hij with
  | refl => exact id
  | tail _ e ih =>
    obtain ⟨hxy, A, ha, hax, hay⟩ := e
    exact fun hby => ih (h A ha hxy hax hay hby)

private theorem oriented_chain {cols : List Column} {A : Column} (hc : Chain cols A)
    {i j : ℕ} (hij : i < j) (hai : A i) (haj : A j) : Reach cols i j := by
  rcases hc hai haj with h | h
  · exact h
  · exact False.elim ((Nat.not_lt_of_ge (reach_le h)) hij)

/-- Inserting the ideal closure of a chain preserves every old column and the
whole suffix, and creates no new reachability in the enlarged prefix. -/
theorem insert_chain_closure {left right : List Column} {A : Column}
    (h : CornerFree (left ++ right)) (hc : Chain left A) :
    CornerFree (left ++ down left A :: right) ∧
      (∀ i j, Reach (left ++ [down left A]) i j ↔ Reach left i j) := by
  obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp h
  have hchain := down_chain hl hc
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨hl, List.pairwise_cons.mpr ⟨?_, hr⟩, ?_⟩
    · intro B hB i j hij hdi hdj hbj
      exact ideal_of_obeys (fun V hV => hcross V hV B hB)
        (oriented_chain hchain hij hdi hdj) hbj
    · intro V hV B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · intro i j hij hvi hvj hdj
        exact down_ideal (.single ⟨hij, V, hV, hvi, hvj⟩) hdj
      · exact hcross V hV B hB
  · intro i j
    constructor
    · intro path
      induction path with
      | refl => exact .refl
      | tail _ e ih =>
        obtain ⟨huv, B, hB, hbu, hbv⟩ := e
        rcases List.mem_append.mp hB with hB | hB
        · exact ih.tail ⟨huv, B, hB, hbu, hbv⟩
        · obtain rfl := List.mem_singleton.mp hB
          exact ih.trans (oriented_chain hchain huv hbu hbv)
    · apply Relation.ReflTransGen.mono
      rintro u v ⟨huv, B, hB, hbu, hbv⟩
      exact ⟨huv, B, List.mem_append.mpr (Or.inl hB), hbu, hbv⟩

/-- For two nested sampled supports, the inserted support lies between them.
The old columns on both sides stay at their original relative positions. -/
theorem interpolate_sampled_column {left right : List Column} {A B : Column}
    (h : CornerFree (left ++ right)) (ha : A ∈ left) (hb : B ∈ right)
    (hab : ∀ i, A i → B i) :
    CornerFree (left ++ down left A :: right) ∧
      (∀ i j, Reach (left ++ [down left A]) i j ↔ Reach left i j) ∧
      (∀ i, A i → down left A i) ∧ (∀ i, down left A i → B i) := by
  obtain ⟨hfree, hreach⟩ := insert_chain_closure h (support_chain ha)
  obtain ⟨_, _, hcross⟩ := List.pairwise_append.mp h
  refine ⟨hfree, hreach, fun i hai => ⟨i, hai, .refl⟩, ?_⟩
  rintro i ⟨j, haj, hij⟩
  exact ideal_of_obeys (fun V hV => hcross V hV B hb) hij (hab _ haj)

end OrderedCorner
