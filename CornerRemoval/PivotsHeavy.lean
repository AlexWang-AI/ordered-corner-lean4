import CornerRemoval.PivotsMatrix
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Quantitative conversion of row-pair covers to a staircase whose new
corners all hit a small exceptional set. -/
namespace CornerRemoval

open Finset

/-- First half of the counting proof, with the cutoff and class size rounded
in opposite directions so that no extra additive error enters the estimate. -/
theorem heavy_pivot_repair {n : ℕ} (M : Rect n n)
    (K : Pair n → Finset (Fin n)) (hn : 0 < n) (x : ℝ) (hx : 0 < x)
    (hmass : ((∑ p, (K p).card : ℕ) : ℝ) ≤ 2*x^5*(n:ℝ)^3)
    (meet : ∀ p q, IsCopy M p q → q.1 ∈ K p ∨ q.2 ∈ K p) :
    ∃ (m : ℕ) (group : Fin n → Option (Fin m)) (A : Rect n n) (E : Finset (Cell n n)),
      (m:ℝ)*x ≤ 1 ∧
      (∀ c, group c = none → ∀ i, ¬ A i c) ∧
      (∀ c d, c ≤ d → group c = group d → ∀ i, A i c → A i d) ∧
      (E.card:ℝ) ≤ x^3*(n:ℝ)^2 ∧
      (cost M A:ℝ) ≤ (3*x+x^3)*(n:ℝ)^2 ∧
      ∀ p q, IsCopy A p q →
        (∀ i, i=p.1 ∨ i=p.2 → ∀ c, c=q.1 ∨ c=q.2 → (i,c) ∉ E) → IsCopy M p q := by
  classical
  let H := ⌊x^4*(n:ℝ)^2⌋₊
  let s := ⌈(n:ℝ)*x⌉₊
  let D := heavyRows K H
  let B := zeroRows M D
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < s := Nat.ceil_pos.mpr (mul_pos hn' hx)
  have hfac : 0 < x^4*(n:ℝ)^2 := by positivity
  have hH : (H:ℝ) ≤ x^4*(n:ℝ)^2 := Nat.floor_le hfac.le
  have hH' : x^4*(n:ℝ)^2 ≤ (H:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hsn : (n:ℝ)*x ≤ s := Nat.le_ceil _
  have hs' : ((s-1:ℕ):ℝ) ≤ (n:ℝ)*x := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hs), Nat.cast_one]
    have hl : (s:ℝ) < (n:ℝ)*x+1 := Nat.ceil_lt_add_one (mul_nonneg hn'.le hx.le)
    linarith
  have hb : (D.card:ℝ)*((H:ℝ)+1) ≤ ((∑ p, (K p).card : ℕ) : ℝ) := by
    exact_mod_cast heavyRows_count K H
  have hd : (D.card:ℝ) ≤ 2*x*n := by
    apply (mul_le_mul_iff_left₀ hfac).mp
    calc
      _ ≤ D.card*((H:ℝ)+1) := mul_le_mul_of_nonneg_left hH' (by positivity)
      _ ≤ _ := hb.trans hmass
      _ = (2*x*n)*(x^4*(n:ℝ)^2) := by ring
  obtain ⟨m,group,A,E,hpack,blank,nested,_,hE,costB,inheritB⟩ :=
    pivot_repair B ∅ (survivingCover K D) s H hs
      (survivingCover_ok M K D meet) (survivingCover_cost K H)
  have hp : (m:ℝ)*s ≤ n := by exact_mod_cast hpack
  have hm : (m:ℝ)*x ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hn').mp
    calc
      ((m:ℝ)*x)*n = m*(n*x) := by ring
      _ ≤ m*s := mul_le_mul_of_nonneg_left hsn (by positivity)
      _ ≤ n := hp
      _ = 1*(n:ℝ) := by ring
  have he : (E.card:ℝ) ≤ x^3*(n:ℝ)^2 := by
    calc
      (E.card:ℝ) ≤ (m:ℝ)*H := by exact_mod_cast hE
      _ ≤ m*(x^4*(n:ℝ)^2) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ = ((m:ℝ)*x)*(x^3*(n:ℝ)^2) := by ring
      _ ≤ 1*(x^3*(n:ℝ)^2) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  refine ⟨m,group,A,E,hm,blank,nested,he,?_,?_⟩
  · have hz : (cost M B:ℝ) ≤ D.card*(n:ℝ) := by exact_mod_cast zeroRows_cost M D
    have hc : (cost B A:ℝ) ≤ E.card+(n:ℝ)*((s-1:ℕ):ℝ) := by
      simp only [card_empty, zero_add] at costB
      exact_mod_cast costB
    have htri : (cost M A:ℝ) ≤ cost M B + (cost B A:ℝ) := by
      exact_mod_cast cost_triangle M B A
    calc
      _ ≤ (cost M B:ℝ) + (cost B A:ℝ) := htri
      _ ≤ D.card*(n:ℝ) + (E.card+(n:ℝ)*((s-1:ℕ):ℝ)) := add_le_add hz hc
      _ ≤ (2*x*n)*n + (x^3*(n:ℝ)^2 + n*(n*x)) :=
        add_le_add (mul_le_mul_of_nonneg_right hd hn'.le)
          (add_le_add he (mul_le_mul_of_nonneg_left hs' hn'.le))
      _ = _ := by ring
  · intro p q ha clean
    apply zeroRows_inherit (M := M) (D := D)
    exact inheritB p q ha fun i hi c hc => ⟨Finset.notMem_empty _, clean i hi c hc⟩

end CornerRemoval
