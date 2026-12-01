import CornerRemoval

/-! The sixteen-pattern corollary with the single external theorem stated in
the form of Lupini, *Polynomial removal for the ordered two-by-two identity
matrix*, Theorem 5.5 (2 November 2026, DOI 10.5281/zenodo.23618367).
Both the coefficient and the exponent in that theorem are positive reals. -/

namespace CornerRemoval.Orbit

/-- The real-exponent statement of Lupini's Theorem 5.5 on hosts of order at
least two implies the integer-exponent polynomial bound for all 16 patterns. -/
theorem all_patterns_of_lupini
    (lupini : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (M : Rect n n) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ε*(n:ℝ)^2 ≤ (patternDistance diagonalRep M : ℝ) →
        c*ε^C*(n:ℝ)^4 ≤ ((patternCopies diagonalRep M).card : ℝ)) :
    ∀ Q : Pattern, PolynomialRemoval Q := by
  classical
  obtain ⟨c,C,hc,hC,h⟩ := lupini
  apply all_patterns_iff_ordered_identity.mpr
  let b := min c 1
  have hb : 0 < b := lt_min hc zero_lt_one
  have hb1 : b ≤ 1 := min_le_right ..
  have hbc : b ≤ c := min_le_left ..
  let k := ⌈C⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr hC
  have hbk : b^k ≤ c := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hl,pow_succ]
    exact (mul_le_of_le_one_left hb.le (pow_le_one₀ hb.le hb1)).trans hbc
  refine ⟨1/b, by positivity, k, hk, ?_⟩
  intro n hn M
  let ε := (patternDistance diagonalRep M : ℝ) / (n:ℝ)^2
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hn2 : 0 < (n:ℝ)^2 := by positivity
  have hn4 : 0 < (n:ℝ)^4 := by positivity
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  change (ε/(1/b))^k ≤ ((patternCopies diagonalRep M).card : ℝ)/(n:ℝ)^4
  rcases eq_or_lt_of_le hε0 with hzero | hpos
  · rw [←hzero]
    simpa [hk.ne'] using (show (0:ℝ) ≤ ((patternCopies diagonalRep M).card : ℝ)/(n:ℝ)^4 by positivity)
  have hε1 : ε ≤ 1 := by
    obtain ⟨A,_,he⟩ := pattern_attained diagonalRep M
    have hcap : cost M A ≤ n^2 := by
      simpa [cost,Fintype.card_prod,pow_two] using (mismatches M A).card_le_univ
    have hD : (patternDistance diagonalRep M : ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast he ▸ hcap
    simpa [ε,div_le_iff₀ hn2] using hD
  have hε : ε*(n:ℝ)^2 = (patternDistance diagonalRep M : ℝ) := div_mul_cancel₀ _ hn2.ne'
  have hpow : ε^k ≤ ε^C := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hpos hε1 (Nat.le_ceil C)
  calc
    (ε/(1/b))^k = ε^k*b^k := by simp [mul_pow]
    _ ≤ ε^C*c := mul_le_mul hpow hbk (by positivity) (Real.rpow_nonneg hpos.le _)
    _ = c*ε^C := mul_comm ..
    _ ≤ _ := (le_div_iff₀ hn4).mpr (h n hn M ε hpos hε1 hε.le)

end CornerRemoval.Orbit
