import CornerRemoval.IdentityBlockRepairs
import CornerRemoval.IdentityProjection
import CornerRemoval.IdentityScale
import CornerRemoval.IdentityThin

namespace CornerRemoval.Identity
open Finset Orbit

/-- Polynomial removal for the ordered identity by block repair and sampling.
The entries are edited at their original indices. -/
theorem ordered_identity_bound {n : ℕ} (hn : 2 ≤ n) (M : Rect n n) :
    (((patternDistance diagonalRep M : ℝ)/(n:ℝ)^2)/14)^16 ≤
      ((patternCopies diagonalRep M).card:ℝ)/(n:ℝ)^4 := by
  classical
  let N := (patternCopies diagonalRep M).card
  by_cases h0 : N = 0
  · have hem := Finset.card_eq_zero.mp h0
    have hfree : patternFree diagonalRep M := by
      intro p q h
      have hm : (p,q) ∈ patternCopies diagonalRep M := mem_filter.mpr ⟨mem_univ _,h⟩
      simp [hem] at hm
    have hz : patternDistance diagonalRep M = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using pattern_le_cost diagonalRep M M hfree)
    simp [hz,hem]
  have hn' : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn'
  have hmax : N ≤ n^4 := by
    simpa [N,Fintype.card_prod,pow_succ,Nat.mul_assoc] using
      (patternCopies diagonalRep M).card_le_univ
  obtain ⟨x,hx,hx1,hunit,hN,hrho⟩ := diag_scale hn' (Nat.pos_of_ne_zero h0) hmax
  let L := ⌈(n:ℝ)*x^2⌉₊
  let g := ⌈(n:ℝ)*x^3⌉₊
  let f := @band n L
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hg : 0 < g := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨A,e,he,hnest,hCount,hSort⟩ :=
    Blocks.sorted_block_repair f band_mono (fun b => band_size hL b) M
  obtain ⟨V,hcov,hV⟩ := diag_projection A
  obtain ⟨H,D,hfree,hnested,hCost,hCut⟩ := thin_sorted_blocks A f band_mono
    (fun i j hij hclass => hnest i j hclass hij) V hcov hg
  have hV' : (∑ p, (V p).card)^2 ≤ 4*n^2*N := hV.trans (Nat.mul_le_mul_left _ hCount)
  have hnum := diag_budget hn' hx hx1 hunit hN hSort hCost hCut hV'
  let B : Rect n n := fun i c => A (e i) c
  let F : Rect n n := fun i c => H (e i) c
  have hfin := pullback_free e f band_mono he H hfree hnested
  have hdN : patternDistance diagonalRep M ≤ cost M B + cost A H := calc
    _ ≤ cost M F := pattern_le_cost diagonalRep M F hfin
    _ ≤ cost M B + cost B F := cost_triangle M B F
    _ = _ := congrArg (cost M B + ·) (pullback_cost e A H)
  have hdR : (patternDistance diagonalRep M:ℝ) ≤ (cost M B:ℝ) + (cost A H:ℝ) :=
    by exact_mod_cast hdN
  have hd : (patternDistance diagonalRep M:ℝ)/(n:ℝ)^2/14 ≤ x := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 14)).mpr
    apply (div_le_iff₀ (show (0:ℝ) < (n:ℝ)^2 by positivity)).mpr
    linarith only [hdR.trans hnum]
  exact (pow_le_pow_left₀ (by positivity) hd 16).trans_eq hrho

end CornerRemoval.Identity
