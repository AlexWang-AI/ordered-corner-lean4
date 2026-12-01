import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace CornerRemoval
open Finset

variable {α : Type*} [LinearOrder α]

def inversions (A B : Finset α) := (A ×ˢ B).filter fun p => p.1 < p.2

/-- A set of positions meeting every ordered pair of the two specified letters. -/
theorem inversion_cover (A B : Finset α) :
    ∃ K : Finset α, (∀ a ∈ A, ∀ b ∈ B, a < b → a ∈ K ∨ b ∈ K) ∧
      K.card ≤ 2 * Nat.sqrt (inversions A B).card := by
  classical
  let s := Nat.sqrt (inversions A B).card
  let pref (x : α) := A.filter (· ≤ x)
  let U := A.filter fun x => (pref x).card ≤ s
  let V := B.filter fun y => ∃ x ∈ A, x ∉ U ∧ x < y
  have hu : U.card ≤ s := by
    by_cases h : U.Nonempty
    · let z := U.max' h
      have hz : z ∈ U := U.max'_mem h
      exact (card_le_card (show U ⊆ pref z from fun x hx =>
        mem_filter.mpr ⟨(mem_filter.mp hx).1, U.le_max' x hx⟩)).trans (mem_filter.mp hz).2
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hv : V.card ≤ s := by
    by_cases h : V.Nonempty
    · let z := V.min' h
      have hz : z ∈ V := V.min'_mem h
      obtain ⟨a, ha, hau, haz⟩ := (mem_filter.mp hz).2
      have hs : s < (pref a).card := lt_of_not_ge fun he => hau (mem_filter.mpr ⟨ha, he⟩)
      have hsub : pref a ×ˢ V ⊆ inversions A B := by
        rintro ⟨x,y⟩ hp
        obtain ⟨hx, hy⟩ := mem_product.mp hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩,
          ((mem_filter.mp hx).2.trans_lt haz).trans_le (V.min'_le y hy)⟩
      have hc := card_le_card hsub
      rw [card_product] at hc
      by_contra! hbig
      have hsq := Nat.mul_le_mul hs hbig
      have hlt := Nat.lt_succ_sqrt' (inversions A B).card
      change (inversions A B).card < s.succ ^ 2 at hlt
      rw [pow_two] at hlt
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  refine ⟨U ∪ V, ?_, (card_union_le U V).trans (by omega)⟩
  intro a ha b hb hab
  by_cases hm : a ∈ U
  · exact Or.inl (mem_union_left _ hm)
  · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨hb, a, ha, hm, hab⟩))

end CornerRemoval
