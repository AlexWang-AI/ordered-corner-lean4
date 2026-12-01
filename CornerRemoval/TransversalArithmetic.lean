import CornerRemoval.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

namespace CornerRemoval

/-- Optimize the integer edit count, retaining both ceiling errors. -/
theorem optimize_transversal {n q e : ℕ} (hn : 0 < n) (hq : 0 < q)
    (repair : ∀ s L : ℕ, 0 < s → 0 < L → ∃ m d : ℕ,
      m*s ≤ n ∧ d*L ≤ q ∧ e ≤ q + n*(s-1) + d*n + n*(m*(L-1))) :
    (e : ℝ) / (n : ℝ)^2 ≤ (q : ℝ)/(n : ℝ)^2 + 3 * ((q : ℝ)/(n : ℝ)^2)^(1/3 : ℝ) := by
  let t : ℝ := (q : ℝ)/(n : ℝ)^2
  let x := t^(1/3 : ℝ)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have ht : 0 < t := div_pos hq' (sq_pos_of_pos hn')
  have hx : 0 < x := Real.rpow_pos_of_pos ht _
  have hcube : x^3 = t := by
    rw [show x^3 = x^(3 : ℝ) by norm_cast, ← Real.rpow_mul ht.le]
    norm_num
  have hmass : (q : ℝ) = x^3 * (n : ℝ)^2 := by
    rw [hcube]
    exact (div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hn'))).symm
  let s := ⌈(n : ℝ)*x⌉₊
  let L := ⌈(n : ℝ)*x^2⌉₊
  have hs : 0 < s := Nat.ceil_pos.mpr (mul_pos hn' hx)
  have hL : 0 < L := Nat.ceil_pos.mpr (mul_pos hn' (sq_pos_of_pos hx))
  obtain ⟨m,d,hms,hdL,he⟩ := repair s L hs hL
  have hsLo : (n : ℝ)*x ≤ s := Nat.le_ceil _
  have hLLo : (n : ℝ)*x^2 ≤ L := Nat.le_ceil _
  have hsHi : ((s-1 : ℕ) : ℝ) ≤ (n : ℝ)*x := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (mul_pos hn' hx).le]
  have hLHi : ((L-1 : ℕ) : ℝ) ≤ (n : ℝ)*x^2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (mul_pos hn' (sq_pos_of_pos hx)).le]
  have hms' : (m : ℝ)*s ≤ n := by exact_mod_cast hms
  have hdL' : (d : ℝ)*L ≤ q := by exact_mod_cast hdL
  have hmx : (m : ℝ)*x ≤ 1 := by
    apply le_of_mul_le_mul_right (a := (n : ℝ)) _ hn'
    calc (m : ℝ)*x*n = m*(n*x) := by ring
         _ ≤ m*s := mul_le_mul_of_nonneg_left hsLo (Nat.cast_nonneg m)
         _ ≤ 1*n := by simpa using hms'
  have hd : (d : ℝ) ≤ n*x := by
    apply le_of_mul_le_mul_right (a := (n : ℝ)*x^2) _ (mul_pos hn' (sq_pos_of_pos hx))
    calc (d : ℝ)*(n*x^2) ≤ d*L := mul_le_mul_of_nonneg_left hLLo (Nat.cast_nonneg d)
         _ ≤ q := hdL'
         _ = n*x*(n*x^2) := by rw [hmass]; ring
  have hmL : (m : ℝ)*((L - 1 : ℕ) : ℝ) ≤ n*x := by
    calc (m : ℝ)*((L-1 : ℕ) : ℝ) ≤ m*(n*x^2) :=
           mul_le_mul_of_nonneg_left hLHi (Nat.cast_nonneg m)
         _ = (m*x)*(n*x) := by ring
         _ ≤ 1*(n*x) := mul_le_mul_of_nonneg_right hmx (mul_pos hn' hx).le
         _ = _ := one_mul _
  have he' : (e : ℝ) ≤ q + n*((s-1 : ℕ) : ℝ) + d*n + n*(m*((L-1 : ℕ) : ℝ)) := by
    exact_mod_cast he
  change (e : ℝ) / (n : ℝ)^2 ≤ t + 3*x
  apply (div_le_iff₀ (sq_pos_of_pos hn')).mpr
  have htn : t * (n : ℝ)^2 = q := div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hn'))
  nlinarith [mul_le_mul_of_nonneg_left hsHi hn'.le, mul_le_mul_of_nonneg_right hd hn'.le,
    mul_le_mul_of_nonneg_left hmL hn'.le]

end CornerRemoval
