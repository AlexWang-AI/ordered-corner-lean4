import CornerRemoval.IdentityThreshold
import CornerRemoval.IdentityRestore

namespace CornerRemoval.Identity

/-- Compatible repair charged to the sum of minority orientation counts.
The row-rank permutation is exposed, and all old column weights are
retained exactly. -/
theorem weighted_chain_repair {r n : ℕ} (A : Rect r n) :
    ∃ (C : Rect r n) (rank : Fin r ≃ Fin r),
      (∀ i j, rank i ≤ rank j → ∀ c, C i c → C j c) ∧
      (∀ c, colSum C c = colSum A c) ∧
      (∀ c d, plusCount C c d ≤ plusCount A c d) ∧
      (cost A C)^2 ≤ 16*r*minorityMass A := by
  obtain ⟨B,hnest,hcost⟩ := threshold_approximation A
  obtain ⟨C,rank,hm,hw,hp,hres⟩ := restore_column_sums A B hnest
  refine ⟨C,rank,hm,hw,hp,?_⟩
  have ht : cost A C ≤ 2*cost A B := (cost_triangle A B C).trans (by omega)
  calc (cost A C)^2 ≤ (2 * cost A B)^2 := Nat.pow_le_pow_left ht 2
       _ = 4*(cost A B)^2 := by ring
       _ ≤ 4 * (4*r*minorityMass A) := Nat.mul_le_mul_left 4 hcost
       _ = _ := by ring

end CornerRemoval.Identity
