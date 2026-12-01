import CornerRemoval.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CornerRemoval

theorem projection_mass_bound {n z N : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : z ^ 2 ≤ 4 * n^2 * N) (hN : (N : ℝ) = x^10 * (n : ℝ)^4) :
    (z : ℝ) ≤ 2 * x^5 * (n : ℝ)^3 := by
  have h' : (z:ℝ)^2 ≤ 4 * (n:ℝ)^2 * (N:ℝ) := by exact_mod_cast h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [hN] at h'
  linarith only [show 4 * (n:ℝ)^2 * (x^10 * (n:ℝ)^4) = (2*x^5*(n:ℝ)^3)^2 by ring, h']

theorem block_repair_budget {n m D E V L : ℕ} {x : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hceil : L = ⌈(n:ℝ) * x^2⌉₊) (hm : (m:ℝ)*x ≤ 1)
    (he : (E:ℝ) ≤ x^3*(n:ℝ)^2) (hv : (V:ℝ) ≤ 2*x^5*(n:ℝ)^3)
    (hs : D*L^2 ≤ E*L + V) :
    ((D*n+n*(m*(2*(L-1))) : ℕ) : ℝ) ≤ 5*x*(n:ℝ)^2 := by
  subst L
  let l := ⌈(n:ℝ)*x^2⌉₊
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnx : 0 < (n:ℝ)*x^2 := by positivity
  have hlp : 0 < l := Nat.ceil_pos.mpr hnx
  have hlp' : (0:ℝ) < l := by exact_mod_cast hlp
  have hlo : (n:ℝ)*x^2 ≤ l := Nat.le_ceil _
  have hhi : ((l-1:ℕ):ℝ) ≤ (n:ℝ)*x^2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hnx.le]
  have hm1 : (m:ℝ) * ((l-1:ℕ):ℝ) ≤ (n:ℝ)*x := calc
    _ ≤ (m:ℝ) * ((n:ℝ)*x^2) := by gcongr
    _ = ((m:ℝ)*x) * ((n:ℝ)*x) := by ring
    _ ≤ 1 * ((n:ℝ)*x) := by gcongr
    _ = _ := one_mul _
  have hsample : (D:ℝ)*(l:ℝ)^2 ≤ (E:ℝ)*l + V := by exact_mod_cast hs
  have hE : (E:ℝ)*l ≤ (x*n)*(l:ℝ)^2 := calc
    _ ≤ (x^3*(n:ℝ)^2) * l := by gcongr
    _ = (x*n)*((n:ℝ)*x^2)*l := by ring
    _ ≤ (x*n)*(l:ℝ)*l := by gcongr
    _ = _ := by ring
  have hV : (V:ℝ) ≤ (2*x*n)*(l:ℝ)^2 := calc
    _ ≤ 2*x^5*(n:ℝ)^3 := hv
    _ = (2*x*n)*((n:ℝ)*x^2)^2 := by ring
    _ ≤ _ := by gcongr
  have hd : (D:ℝ) ≤ 3*x*n := by
    apply (mul_le_mul_iff_left₀ (show 0 < (l:ℝ)^2 by positivity)).mp
    nlinarith only [hsample, hE, hV]
  change ((D*n+n*(m*(2*(l-1))) : ℕ) : ℝ) ≤ _
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hd hn'.le,
    mul_le_mul_of_nonneg_left hm1 hn'.le]

/-- Normalize the nonzero copy count by its positive tenth root. -/
theorem copy_scale {n : ℕ} (M : Rect n n) (hn : 0 < n) (hN : (copies M).card ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ (↑(copies M).card : ℝ) = x^10*(n:ℝ)^4 ∧
      x^10 = copyDensity M := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < (copies M).card := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hmax : (copies M).card ≤ n^4 := by
    calc
      _ ≤ Fintype.card (Pair n × Pair n) := Finset.card_le_univ _
      _ = n^4 := by simp [Fintype.card_prod]; ring
  have hpos : 0 < copyDensity M := div_pos hN' (by positivity)
  have hle : copyDensity M ≤ 1 := by
    rw [copyDensity, div_le_one (by positivity)]
    exact_mod_cast hmax
  let x := (copyDensity M) ^ ((10:ℝ)⁻¹)
  have hx : 0 < x := Real.rpow_pos_of_pos hpos _
  have hpow : x^10 = copyDensity M := Real.rpow_inv_natCast_pow hpos.le (by norm_num : (10:ℕ) ≠ 0)
  refine ⟨x,hx, (pow_le_pow_iff_left₀ hx.le zero_le_one (by norm_num : (10:ℕ) ≠ 0)).mp ?_, ?_,hpow⟩
  · simpa [hpow] using hle
  · rw [hpow,copyDensity, div_mul_cancel₀ _ (by positivity)]

end CornerRemoval
