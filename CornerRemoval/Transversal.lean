import CornerRemoval.InterpolationMatrix
import CornerRemoval.PivotsMatrix
import CornerRemoval.SamplingClasses
import CornerRemoval.TransversalArithmetic

namespace CornerRemoval

open OrderedCorner

/-- Repair from a set hitting all original corners. Both additions and removals
of one-entries are included in the distance, and every outcome is globally free. -/
theorem removal_from_transversal {n : ℕ} (hn : 0 < n) (M : Rect n n)
    (T : Finset (Cell n n)) (hit : Hits M T) :
    editDensity M ≤ (T.card : ℝ)/(n : ℝ)^2 + 3 * ((T.card : ℝ)/(n : ℝ)^2)^(1/3 : ℝ) := by
  classical
  by_cases hzero : T.card = 0
  · have hem := Finset.card_eq_zero.mp hzero
    have hfree : Free M := by
      intro p q hc
      simpa [hem] using hit p q hc
    have he := (distance_zero_iff M).mpr hfree
    simp [editDensity,he,hzero]
  apply optimize_transversal hn (Nat.pos_of_ne_zero hzero)
  intro s L hs hL
  have hp := Pivot.empty_pairCover_of_hits M T (fun i j c d => hit (i,j) (c,d))
  obtain ⟨m,group,A,E,hm,hblank,hnested,_,hE,ha,inherit⟩ :=
    pivot_repair M T (fun _ _ => ∅) s 0 hs hp (by simp)
  have hem : E = ∅ := Finset.card_eq_zero.mp (by simpa using hE)
  obtain ⟨K,D,gaps,discard,hd⟩ := Sampling.residue_sample_columns group T hL
  have hsurvive (p q : Pair n) (hcopy : IsCopy A p q) (hk₁ : q.1 ∈ K) (hk₂ : q.2 ∈ K) :
      p.1 ∈ D ∨ p.2 ∈ D := by
    by_contra! hn
    have avoid (i : Fin n) (hi : i = p.1 ∨ i = p.2) (c : Fin n) (hc : c = q.1 ∨ c = q.2) :
        (i,c) ∉ T := by
      intro h
      have hk : c ∈ K := hc.elim (fun e => e ▸ hk₁) (fun e => e ▸ hk₂)
      have hiD := discard i c h hk
      exact hi.elim (fun e => hn.1 (e ▸ hiD)) (fun e => hn.2 (e ▸ hiD))
    have hmcopy := inherit p q hcopy (fun i hi c hc => ⟨avoid i hi c hc, by simp [hem]⟩)
    rcases hit p q hmcopy with h | h | h | h
    · exact avoid _ (.inl rfl) _ (.inl rfl) h
    · exact avoid _ (.inl rfl) _ (.inr rfl) h
    · exact avoid _ (.inr rfl) _ (.inl rfl) h
    · exact avoid _ (.inr rfl) _ (.inr rfl) h
  obtain ⟨B,hf,_,_,hb⟩ := repair_from_anchor_rows A group K D (L-1) hblank hnested gaps hsurvive
  refine ⟨m,D.card,hm,hd,?_⟩
  calc distance M ≤ cost M B := distance_le_cost M B hf
       _ ≤ cost M A + cost A B := cost_triangle M A B
       _ ≤ _ := by simpa [hem, Nat.add_assoc] using Nat.add_le_add ha hb

/-- The two successive inequalities in the transversal theorem, including
the simplified estimate for a set of cell density at most one. -/
theorem transversal_estimates {n : ℕ} (hn : 0 < n) (M : Rect n n)
    (T : Finset (Cell n n)) (hit : Hits M T) :
    let t := (T.card : ℝ)/(n : ℝ)^2
    editDensity M ≤ t + 3*t^(1/3 : ℝ) ∧ t + 3*t^(1/3 : ℝ) ≤ 4*t^(1/3 : ℝ) := by
  dsimp only
  refine ⟨removal_from_transversal hn M T hit, ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsize : T.card ≤ n^2 := by simpa [Fintype.card_prod, pow_two] using T.card_le_univ
  have ht : 0 ≤ (T.card : ℝ)/(n : ℝ)^2 := by positivity
  have ht₁ : (T.card : ℝ)/(n : ℝ)^2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hn')).mpr (by exact_mod_cast hsize)
  linarith [Real.self_le_rpow_of_le_one ht ht₁ (by norm_num : (1/3 : ℝ) ≤ 1)]

end CornerRemoval
