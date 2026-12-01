import CornerRemoval.Projections
import CornerRemoval.PivotsHeavy
import CornerRemoval.SamplingClasses
import CornerRemoval.InterpolationMatrix
import CornerRemoval.MainArithmetic

namespace CornerRemoval

/-- Polynomial removal for the ordered induced pattern with rows 10 and 11.
The normalization is by n⁴ for copies and n² for Hamming edits. -/
theorem polynomial_removal {n : ℕ} (hn : 2 ≤ n) (M : Rect n n) :
    (editDensity M / 9)^10 ≤ copyDensity M := by
  classical
  by_cases hzero : (copies M).card = 0
  · have hd0 := (distance_zero_iff M).mpr ((free_iff_no_copies M).mpr hzero)
    simp [editDensity,copyDensity,hd0,hzero]
  have hn0 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  obtain ⟨x,hx,hx1,hN,hpow⟩ := copy_scale M hn0 hzero
  obtain ⟨U,hU,_,hsU⟩ := row_projection M
  obtain ⟨V,hV,hsV⟩ := column_projection M
  have huMass := projection_mass_bound hx.le hsU hN
  have hvMass := projection_mass_bound hx.le hsV hN
  obtain ⟨m,group,A,E,hm,blank,nested,hE,cMA,inherit⟩ :=
    heavy_pivot_repair M U hn0 x hx huMass hU
  let L := ⌈(n:ℝ)*x^2⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨K,D,hG,marks,pairs,budget⟩ := Sampling.block_sample_columns group E V hL
  have hitsAnchors (p q : Pair n) (h : IsCopy A p q) (ha : q.1 ∈ K) (hb : q.2 ∈ K) :
      p.1 ∈ D ∨ p.2 ∈ D := by
    by_contra! hd
    have outside : ∀ i, i = p.1 ∨ i = p.2 → ∀ c, c = q.1 ∨ c = q.2 → (i,c) ∉ E := by
      intro i hi c hc hE'
      have hcol : c ∈ K := hc.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
      have hr := marks i c hE' hcol
      rcases hi with rfl | rfl
      · exact hd.1 hr
      · exact hd.2 hr
    have hcov := hV p q (inherit p q h outside)
    have incl := pairs q h.2.1 ha hb
    exact hcov.elim (fun h' => hd.1 (incl h')) (fun h' => hd.2 (incl h'))
  obtain ⟨B,hB,_,_,cAB⟩ :=
    repair_from_anchor_rows A group K D _ blank nested hG hitsAnchors
  have hCB := block_repair_budget hn0 hx (show L = _ from rfl) hm hE hvMass budget
  have hc : distance M ≤ cost M A + (D.card*n+n*(m*(2*(L-1)))) :=
    (distance_le_cost M B hB).trans ((cost_triangle M A B).trans (Nat.add_le_add_left cAB _))
  have hc' : (distance M:ℝ) ≤ (cost M A:ℝ) + ((D.card*n+n*(m*(2*(L-1))) : ℕ):ℝ) := by
    exact_mod_cast hc
  have hsmall : x^3 ≤ x := by
    calc
      _ = x * x^2 := by ring
      _ ≤ x * 1 := by gcongr; exact pow_le_one₀ hx.le hx1
      _ = x := mul_one _
  have hD : editDensity M ≤ 9*x := by
    apply (div_le_iff₀ (show 0 < (n:ℝ)^2 by positivity)).mpr
    nlinarith only [hc',cMA,hCB,mul_le_mul_of_nonneg_right hsmall (sq_nonneg (n:ℝ))]
  rw [← hpow]
  exact pow_le_pow_left₀ (by unfold editDensity; positivity) (by linarith : editDensity M/9 ≤ x) _

end CornerRemoval
