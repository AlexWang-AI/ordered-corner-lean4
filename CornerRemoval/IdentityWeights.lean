import CornerRemoval.Projections
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

namespace CornerRemoval.Identity
open Finset
variable {r n : ℕ}

noncomputable def colSupport (A : Rect r n) (c : Fin n) : Finset (Fin r) := by
  classical exact univ.filter (fun i => A i c)

noncomputable def colSum (A : Rect r n) (c : Fin n) := (colSupport A c).card

noncomputable def plusCount (A : Rect r n) (c d : Fin n) : ℕ := by
  classical exact (univ.filter fun i => A i c ∧ ¬ A i d).card

noncomputable def minorityMass (A : Rect r n) : ℕ :=
  ∑ c, ∑ d ∈ univ.filter (c < ·), min (plusCount A c d) (plusCount A d c)

theorem plusCount_sdiff (A : Rect r n) (c d : Fin n) :
    plusCount A c d = (colSupport A c \ colSupport A d).card := by
  classical
  unfold plusCount
  congr 1
  ext i
  simp [colSupport]

theorem colSum_balance (A : Rect r n) (c d : Fin n) :
    colSum A c + plusCount A d c = colSum A d + plusCount A c d := by
  rw [plusCount_sdiff,plusCount_sdiff]
  have h := card_sdiff_add_card_inter (colSupport A c) (colSupport A d)
  have h' := card_sdiff_add_card_inter (colSupport A d) (colSupport A c)
  rw [Finset.inter_comm] at h'
  unfold colSum
  omega

/-- A bijective ranking of a finite list of weights by increasing weight.
Equal weights are ordered by their original indices. -/
theorem exists_weight_rank {k : ℕ} (w : Fin k → ℕ) :
    ∃ e : Fin k ≃ Fin k, ∀ i j, e i ≤ e j → w i ≤ w j := by
  classical
  let key (i : Fin k) := w i * k + i.val
  have hdiv (i : Fin k) : key i / k = w i := by
    simp [key, Nat.mul_comm (w i) k, Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt]
  have hmod (i : Fin k) : key i % k = i.val := by simp [key, Nat.mod_eq_of_lt i.isLt]
  have hi : Function.Injective key := fun a b h => Fin.ext (by rw [← hmod a, ← hmod b,h])
  let S := univ.image key
  have hcard : S.card = k := by simp [S, card_image_of_injective _ hi]
  let f : Fin k → S := fun i => ⟨key i,mem_image_of_mem _ (mem_univ _)⟩
  have hsur : Function.Surjective f := by
    rintro ⟨a,ha⟩
    obtain ⟨i,_,h⟩ := mem_image.mp ha
    exact ⟨i,Subtype.ext h⟩
  let ei := Equiv.ofBijective f ⟨fun _ _ h => hi (congrArg Subtype.val h),hsur⟩
  let ord := S.orderIsoOfFin hcard
  refine ⟨ei.trans ord.symm.toEquiv,?_⟩
  intro i j h
  have hk : key i ≤ key j := ord.symm.le_iff_le.mp h
  rw [← hdiv i, ← hdiv j]
  exact Nat.div_le_div_right hk

private theorem split_upper (f : Fin n → Fin n → ℕ) (diag : ∀ c, f c c = 0) :
    (∑ c, ∑ d, f c d) = ∑ c, ∑ d ∈ univ.filter (c < ·), (f c d + f d c) := by
  classical
  let g (c d : Fin n) := if c < d then f c d else 0
  let h (c d : Fin n) := if c < d then f d c else 0
  have spl (c d : Fin n) : f c d = g c d + h d c := by
    rcases lt_trichotomy c d with ht | rfl | ht
    · simp [g,h,ht,not_lt.mpr ht.le]
    · simp [g,h,diag]
    · simp [g,h,ht,not_lt.mpr ht.le]
  calc (∑ c, ∑ d, f c d) = ∑ c, ∑ d, (g c d + h d c) :=
         sum_congr rfl (fun c _ => sum_congr rfl fun d _ => spl c d)
       _ = (∑ c, ∑ d, g c d) + ∑ c, ∑ d, h d c := by simp [sum_add_distrib]
       _ = (∑ c, ∑ d, g c d) + ∑ d, ∑ c, h d c := by rw [sum_comm (f := fun c d => h d c)]
       _ = _ := by
         simp only [sum_filter]
         rw [← sum_add_distrib]
         apply sum_congr rfl
         intro c _
         rw [← sum_add_distrib]
         apply sum_congr rfl
         intro d _
         by_cases hz : c<d <;> simp [g,h,hz]

theorem sum_minorities (A : Rect r n) (e : Fin n ≃ Fin n)
    (mono : ∀ c d, e c ≤ e d → colSum A c ≤ colSum A d) :
    (∑ c, ∑ d, if e c < e d then plusCount A c d else 0) = minorityMass A := by
  classical
  rw [split_upper _ (by simp)]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d hd
  have hne : e c ≠ e d := fun h => (mem_filter.mp hd).2.ne (e.injective h)
  have hb := colSum_balance A c d
  rcases lt_or_gt_of_ne hne with he | he
  · have h := mono _ _ he.le
    simp [he,not_lt.mpr he.le,min_eq_left (show plusCount A c d ≤ plusCount A d c by omega)]
  · have h := mono _ _ he.le
    simp [he,not_lt.mpr he.le,min_eq_right (show plusCount A d c ≤ plusCount A c d by omega)]

end CornerRemoval.Identity
