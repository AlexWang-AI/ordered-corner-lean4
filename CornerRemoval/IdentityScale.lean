import CornerRemoval.CornerOrbit
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CornerRemoval.Identity
open Finset Orbit

def band {n : ℕ} (L : ℕ) (i : Fin n) : Fin (n/L+1) :=
  ⟨i.val/L, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

theorem band_mono {n L : ℕ} : Monotone (@band n L) :=
  fun _ _ h => Nat.div_le_div_right h

theorem band_size {n L : ℕ} (hL : 0 < L) (b : Fin (n/L+1)) :
    (univ.filter (fun i : Fin n => band L i = b)).card ≤ L := by
  classical
  let rem (i : Fin n) : Fin L := ⟨i.val%L, Nat.mod_lt _ hL⟩
  have h := card_le_card_of_injOn (s := univ.filter (fun i : Fin n => band L i = b))
    (t := univ) rem (fun _ _ => mem_univ _) (by
      intro i hi j hj he
      have hei := congrArg Fin.val (mem_filter.mp hi).2
      have hej := congrArg Fin.val (mem_filter.mp hj).2
      have hr := congrArg Fin.val he
      change i.val%L = j.val%L at hr
      change i.val/L = b.val at hei
      change j.val/L = b.val at hej
      apply Fin.ext
      calc i.val = i.val%L + L*(i.val/L) := (Nat.mod_add_div _ _).symm
           _ = j.val%L + L*(j.val/L) := by rw [hr,hei,hej]
           _ = j.val := Nat.mod_add_div _ _)
  simpa using h

theorem diag_scale {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (hmax : N ≤ n^4) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ 1 ≤ (n:ℝ)*x^4 ∧
      (N:ℝ) = x^16*(n:ℝ)^4 ∧ x^16 = (N:ℝ)/(n:ℝ)^4 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  let ρ := (N:ℝ)/(n:ℝ)^4
  have hρ : 0 < ρ := div_pos hN' (by positivity)
  have hρ' : ρ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hmax)
  let x := ρ ^ ((16:ℝ)⁻¹)
  have hx : 0 < x := Real.rpow_pos_of_pos hρ _
  have hd : x^16 = ρ := Real.rpow_inv_natCast_pow hρ.le (by norm_num : (16:ℕ) ≠ 0)
  have hmass : (N:ℝ) = x^16*(n:ℝ)^4 := by rw [hd]; exact (div_mul_cancel₀ _ (by positivity)).symm
  refine ⟨x,hx,(pow_le_pow_iff_left₀ hx.le zero_le_one (by norm_num : (16:ℕ) ≠ 0)).mp
    (by simpa [hd] using hρ'),?_,hmass,hd⟩
  apply (pow_le_pow_iff_left₀ zero_le_one (by positivity) (by norm_num : (4:ℕ) ≠ 0)).mp
  have hh : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [hmass] at hh
  linarith only [hh, show ((n:ℝ)*x^4)^4 = x^16*(n:ℝ)^4 by ring,
    show (1:ℝ)^4 = 1 by norm_num]

theorem diag_budget {n N d₁ d₂ D V : ℕ} {x : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hx1 : x ≤ 1) (hunit : 1 ≤ (n:ℝ)*x^4)
    (hN : (N:ℝ) = x^16*(n:ℝ)^4) :
    let L := ⌈(n:ℝ)*x^2⌉₊
    let g := ⌈(n:ℝ)*x^3⌉₊
    let k := n/L + 1
    (d₁:ℝ)^2 ≤ 16*n*((n:ℝ)^2*L+2*(n:ℝ)*Real.sqrt N) →
    d₂ ≤ n*(D+k*(2*(g-1))) →
    D*g^2 ≤ V → V^2 ≤ 4*n^2*N →
    (d₁:ℝ)+(d₂:ℝ) ≤ 14*x*(n:ℝ)^2 := by
  intro L g k hrepair hthin hdis hV
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have Lpos : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have gpos : 0 < g := Nat.ceil_pos.mpr (by positivity)
  have hL : (n:ℝ)*x^2 ≤ L := Nat.le_ceil _
  have hg : (n:ℝ)*x^3 ≤ g := Nat.le_ceil _
  have x24 : x^4 ≤ x^2 := pow_le_pow_of_le_one hx.le hx1 (by decide)
  have x28 : x^8 ≤ x^2 := pow_le_pow_of_le_one hx.le hx1 (by decide)
  have hLmax : (L:ℝ) ≤ 2*(n:ℝ)*x^2 := by
    have hu := hunit.trans (mul_le_mul_of_nonneg_left x24 hn'.le)
    have hl' : (L:ℝ) < (n:ℝ)*x^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hgmax : ((g-1:ℕ):ℝ) ≤ (n:ℝ)*x^3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hg' : (g:ℝ) < (n:ℝ)*x^3+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hk : (k:ℝ)*x^2 ≤ 2 := by
    have hdiv : ((n/L:ℕ):ℝ)*L ≤ n := by exact_mod_cast Nat.div_mul_le_self n L
    have ha := (mul_le_mul_of_nonneg_left hL (show 0 ≤ ((n/L:ℕ):ℝ) by positivity)).trans hdiv
    have hb : ((n/L:ℕ):ℝ)*x^2 ≤ 1 := by
      apply (mul_le_mul_iff_left₀ hn').mp
      nlinarith only [ha]
    change ((n/L+1:ℕ):ℝ) * x^2 ≤ 2
    push_cast
    nlinarith only [hb,pow_le_one₀ hx.le hx1 (n:=2)]
  have hsqrt : Real.sqrt (N:ℝ) = x^8*(n:ℝ)^2 := by
    rw [hN, show x^16*(n:ℝ)^4 = (x^8*(n:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have inner : (n:ℝ)^2*L+2*(n:ℝ)*Real.sqrt N ≤ 4*x^2*(n:ℝ)^3 := by
    rw [hsqrt]
    nlinarith only [mul_le_mul_of_nonneg_left hLmax (sq_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_right x28 (show 0 ≤ (n:ℝ)^3 by positivity)]
  have ha : (d₁:ℝ) ≤ 8*x*(n:ℝ)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hrepair, mul_le_mul_of_nonneg_left inner (show 0 ≤ 16*(n:ℝ) by positivity)]
  have hV' : (V:ℝ) ≤ 2*x^8*(n:ℝ)^3 := by
    have hv : (V:ℝ)^2 ≤ 4*(n:ℝ)^2*(N:ℝ) := by exact_mod_cast hV
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [hN] at hv
    nlinarith only [hv]
  have hhD : (D:ℝ) ≤ 2*x^2*(n:ℝ) := by
    have hh : (D:ℝ)*(g:ℝ)^2 ≤ V := by exact_mod_cast hdis
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg 2)
      (show (0:ℝ) ≤ D by positivity)
    apply (mul_le_mul_iff_left₀ (show 0 < ((n:ℝ)*x^3)^2 by positivity)).mp
    nlinarith only [hl,hh,hV']
  have hD : (D:ℝ) ≤ 2*x*n := hhD.trans (by
    gcongr; simpa using pow_le_pow_of_le_one hx.le hx1 (by decide : 1 ≤ 2))
  have hkg : (k:ℝ)*((g-1:ℕ):ℝ) ≤ 2*x*n := calc
    _ ≤ (k:ℝ)*((n:ℝ)*x^3) := by gcongr
    _ = ((k:ℝ)*x^2)*(x*n) := by ring
    _ ≤ 2*(x*n) := by gcongr
    _ = _ := by ring
  have hthin' : (d₂:ℝ) ≤ n*((D:ℝ)+(k:ℝ)*(2*((g-1:ℕ):ℝ))) := by exact_mod_cast hthin
  nlinarith only [ha,hthin',mul_le_mul_of_nonneg_left hD hn'.le,
    mul_le_mul_of_nonneg_left hkg hn'.le]

end CornerRemoval.Identity
