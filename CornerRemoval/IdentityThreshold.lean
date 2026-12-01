import CornerRemoval.IdentityWeights

namespace CornerRemoval.Identity
open Finset
variable {r n : ℕ}

private theorem upperSets_chain {k : ℕ} (e : Fin k ≃ Fin k) (X Y : Fin k → Prop)
    (hX : ∀ i j, e i ≤ e j → X i → X j) (hY : ∀ i j, e i ≤ e j → Y i → Y j) :
    (∀ i, X i → Y i) ∨ (∀ i, Y i → X i) := by
  by_cases h : ∀ i, X i → Y i
  · exact Or.inl h
  · push Not at h
    obtain ⟨c,hx,hy⟩ := h
    refine Or.inr (fun d hd => ?_)
    rcases le_total (e d) (e c) with h | h
    · exact (hy (hY d c h hd)).elim
    · exact hX c d h hx

/-- The first approximation has nested rows. A row inversion in column-weight
order is charged to the less frequent orientation of its unordered column
pair. Sorting is auxiliary and costs always refer to the original positions. -/
theorem threshold_approximation (A : Rect r n) :
    ∃ B : Rect r n, (∀ i j, (∀ c, B i c → B j c) ∨ (∀ c, B j c → B i c)) ∧
      (cost A B)^2 ≤ 4*r*minorityMass A := by
  classical
  obtain ⟨e,hscore⟩ := exists_weight_rank (colSum A)
  let X (i : Fin r) := univ.filter fun c => A i (e.symm c)
  let Y (i : Fin r) := univ.filter fun c => ¬ A i (e.symm c)
  obtain ⟨K,hK,_,hcost⟩ := cover_family X Y
  let B : Rect r n := fun i c => ∃ a, a ∈ X i ∧ a ∉ K i ∧ a ≤ e c
  have hB (i : Fin r) (c d : Fin n) (hle : e c ≤ e d) : B i c → B i d := by
    rintro ⟨a,hx,ha,hac⟩
    exact ⟨a,hx,ha,hac.trans hle⟩
  refine ⟨B,fun i j => upperSets_chain e (B i) (B j) (hB i) (hB j),?_⟩
  have cover (i : Fin r) (c : Fin n) (hk : e c ∉ K i) : A i c ↔ B i c := by
    constructor
    · intro h
      exact ⟨e c,by simp [X,h],hk,le_rfl⟩
    · rintro ⟨a,hx,ha,hle⟩
      by_contra hz
      have ht : a < e c := lt_of_le_of_ne hle fun eq => by
        subst a
        simp [X,hz] at hx
      exact (hK i a hx (e c) (by simp [Y,hz]) ht).elim ha hk
  let sites (i : Fin r) := ({i} : Finset (Fin r)) ×ˢ (K i).map e.symm.toEmbedding
  have sub : mismatches A B ⊆ univ.biUnion sites := by
    rintro ⟨i,c⟩ h
    have hk : e c ∈ K i := Classical.byContradiction (fun h' => mem_mismatches.mp h (cover i c h'))
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨by simp,mem_map.mpr ⟨_,hk,e.symm_apply_apply _⟩⟩⟩
  have hh : cost A B ≤ ∑ i, (K i).card := (card_le_card sub).trans (by
    simpa [sites] using (card_biUnion_le (s := univ) (t := sites)))
  let f (i : Fin r) (c d : Fin n) := if c < d ∧ A i (e.symm c) ∧ ¬ A i (e.symm d) then 1 else 0
  have hf (i : Fin r) : (inversions (X i) (Y i)).card = ∑ c, ∑ d, f i c d := by
    rw [← Fintype.sum_prod_type']
    have eq : inversions (X i) (Y i) = univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2 ∧ A i (e.symm p.1) ∧ ¬ A i (e.symm p.2)) := by
      ext p
      simp [inversions,X,Y]
      tauto
    rw [eq]
    simp [f]
  have hcol (c d : Fin n) : (∑ i, f i c d) =
      if c < d then plusCount A (e.symm c) (e.symm d) else 0 := by
    by_cases ht : c < d <;> simp [f, ht, plusCount]
  have hsum : (∑ i, (inversions (X i) (Y i)).card) = minorityMass A := by
    simp_rw [hf]
    rw [sum_comm]
    simp_rw [sum_comm (f := fun i d => f i _ d)]
    simp_rw [hcol]
    rw [← sum_minorities A e hscore]
    apply Fintype.sum_equiv e.symm
    intro c
    apply Fintype.sum_equiv e.symm
    intro d
    simp
  rw [hsum,Fintype.card_fin] at hcost
  exact (Nat.pow_le_pow_left hh 2).trans hcost

end CornerRemoval.Identity
