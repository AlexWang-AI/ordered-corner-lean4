import CornerRemoval.IdentityWeights
import Mathlib.Data.Fin.Rev

namespace CornerRemoval.Identity
open Finset
variable {r n : ℕ}

private noncomputable def changeSet (S U : Finset (Fin r)) : Finset (Fin r) :=
  (S \ U) ∪ (U \ S)

private theorem mem_support (A : Rect r n) (i : Fin r) (c : Fin n) :
    i ∈ colSupport A c ↔ A i c := by classical simp [colSupport]

private theorem col_cost (A B : Rect r n) :
    cost A B = ∑ c, (changeSet (colSupport A c) (colSupport B c)).card := by
  classical
  let f (p : Cell r n) := if ¬(A p.1 p.2 ↔ B p.1 p.2) then (1 : ℕ) else 0
  calc cost A B = ∑ p, f p := by simp only [cost,mismatches,f,Finset.sum_boole,Nat.cast_id]
       _ = ∑ i, ∑ c, f (i,c) := Fintype.sum_prod_type' (fun i c => f (i,c))
       _ = ∑ c, ∑ i, f (i,c) := sum_comm
       _ = _ := by
         apply sum_congr rfl
         intro c _
         have h : changeSet (colSupport A c) (colSupport B c) =
             univ.filter (fun i => ¬(A i c ↔ B i c)) := by
           ext i
           simp [changeSet,colSupport]
           tauto
         simp only [h,f,Finset.sum_boole,Nat.cast_id]

private theorem compare_change {S U V : Finset (Fin r)} (he : V.card = S.card)
    (hc : U ⊆ V ∨ V ⊆ U) : (changeSet U V).card ≤ (changeSet S U).card := by
  rcases hc with h | h
  · have hz : U \ V = ∅ := sdiff_eq_empty_iff_subset.mpr h
    simp only [changeSet,hz,empty_union,card_sdiff_of_subset h,he]
    exact (le_card_sdiff _ _).trans (card_le_card subset_union_left)
  · have hz : V \ U = ∅ := sdiff_eq_empty_iff_subset.mpr h
    simp only [changeSet,hz,union_empty,card_sdiff_of_subset h,he]
    exact (le_card_sdiff _ _).trans (card_le_card subset_union_right)

private theorem front_card {k : ℕ} (h : k ≤ r) :
    (univ.filter fun i : Fin r => i.val < k).card = k := by
  by_cases eq : k = r
  · subst k
    simp
  · let cut : Fin r := ⟨k,lt_of_le_of_ne h eq⟩
    have he : (univ.filter fun i : Fin r => i.val < k) = Iio cut := by ext i; simp [cut,Fin.lt_def]
    rw [he,Fin.card_Iio]

/-- Restore the old column sums of a chain of approximating rows. Every
column is moved to the upper segment of the appropriate size in one common
row order, so the cost of restoration is at most that of the approximation. -/
theorem restore_column_sums (A B : Rect r n)
    (nested : ∀ i j, (∀ c, B i c → B j c) ∨ (∀ c, B j c → B i c)) :
    ∃ (C : Rect r n) (rank : Fin r ≃ Fin r),
      (∀ i j, rank i ≤ rank j → ∀ c, C i c → C j c) ∧
      (∀ c, colSum C c = colSum A c) ∧
      (∀ c d, plusCount C c d ≤ plusCount A c d) ∧ cost B C ≤ cost A B := by
  classical
  let row (i : Fin r) := univ.filter (fun c => B i c)
  obtain ⟨rank,hr⟩ := exists_weight_rank (fun i => (row i).card)
  have hB (i j : Fin r) (hle : rank i ≤ rank j) (c : Fin n) (hi : B i c) : B j c := by
    rcases nested i j with h | h
    · exact h c hi
    · have hsub : row j ⊆ row i :=
        fun d hd => mem_filter.mpr ⟨mem_univ _,h d (mem_filter.mp hd).2⟩
      have he := eq_of_subset_of_card_le hsub (hr _ _ hle)
      have hm : c ∈ row i := mem_filter.mpr ⟨mem_univ _,hi⟩
      rw [← he] at hm
      exact (mem_filter.mp hm).2
  let C : Rect r n := fun i c => (rank i).rev.val < colSum A c
  have hC (i j : Fin r) (hle : rank i ≤ rank j) (c : Fin n) (hi : C i c) : C j c :=
    lt_of_le_of_lt (show (rank j).rev.val ≤ (rank i).rev.val from (Fin.rev_le_rev.mpr hle)) hi
  have hweight (c : Fin n) : colSum C c = colSum A c := by
    have he : colSum C c = (univ.filter (fun i : Fin r => i.val < colSum A c)).card := by
      apply card_equiv (rank.trans Fin.revPerm)
      intro i
      simp [colSupport,C,Fin.revPerm]
    exact he.trans (front_card (by simpa [colSum] using (colSupport A c).card_le_univ))
  have hpair (c d : Fin n) : plusCount C c d ≤ plusCount A c d := by
    have hsub {x y : Fin n} (hle : colSum A x ≤ colSum A y) : colSupport C x ⊆ colSupport C y :=
      fun i hi => (mem_support C i y).mpr (lt_of_lt_of_le ((mem_support C i x).mp hi) hle)
    rw [plusCount_sdiff,plusCount_sdiff]
    rcases le_total (colSum A c) (colSum A d) with h | h
    · simp [sdiff_eq_empty_iff_subset.mpr (hsub h)]
    · rw [card_sdiff_of_subset (hsub h)]
      change colSum C c - colSum C d ≤ _
      rw [hweight,hweight]
      exact le_card_sdiff _ _
  refine ⟨C,rank,hC,hweight,hpair,?_⟩
  rw [col_cost,col_cost]
  apply sum_le_sum
  intro c _
  apply compare_change (hweight c)
  by_cases h : colSupport B c ⊆ colSupport C c
  · exact Or.inl h
  · obtain ⟨i,hi,hic⟩ := Finset.not_subset.mp h
    refine Or.inr (fun j hj => ?_)
    rcases le_total (rank j) (rank i) with h | h
    · exact (hic ((mem_support C i c).mpr (hC _ _ h c ((mem_support C j c).mp hj)))).elim
    · exact (mem_support B j c).mpr (hB _ _ h c ((mem_support B i c).mp hi))

end CornerRemoval.Identity
