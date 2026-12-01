import CornerRemoval.CornerOrbit
import CornerRemoval.Projections
import Mathlib.Data.Finset.Sort

/-! Counts of ordered identities across contiguous row blocks. -/
namespace CornerRemoval.Identity.Blocks
open Finset Orbit

variable {n k : ℕ}

def fiber (f : Fin n → Fin k) (b : Fin k) : Finset (Fin n) := univ.filter (fun i => f i=b)

def restriction (f : Fin n → Fin k) (M : Rect n n) (b : Fin k) : Rect (fiber f b).card n :=
  fun i => M ((fiber f b).orderEmbOfFin rfl i)

noncomputable def orient (M : Rect n n) (c d : Fin n) : Finset (Fin n) := by
  classical exact univ.filter fun i => M i c ∧ ¬ M i d

def inBlock (f : Fin n → Fin k) (U : Finset (Fin n)) (b : Fin k) := U.filter fun i => f i=b

noncomputable def between (f : Fin n → Fin k) (U V : Finset (Fin n)) :=
  (U ×ˢ V).filter fun z => f z.1 < f z.2

theorem between_card (f : Fin n → Fin k) (U V : Finset (Fin n)) :
    (between f U V).card = ∑ b, ∑ d, if b<d then
      (inBlock f U b).card*(inBlock f V d).card else 0 := by
  classical
  let label (p : Pair n) : Pair k := (f p.1,f p.2)
  have eq (b d : Fin k) : ((between f U V).filter fun z => label z=(b,d)) =
      if b<d then inBlock f U b ×ˢ inBlock f V d else ∅ := by
    ext ⟨i,j⟩
    by_cases h : b<d <;> simp [between,inBlock,label,h] <;> grind
  rw [card_eq_sum_card_fiberwise (f := label) (t := univ) (fun _ _ => mem_univ _),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  rw [eq]
  split_ifs <;> simp

theorem between_le (f : Fin n → Fin k) (hf : Monotone f) (U V : Finset (Fin n)) :
    between f U V ⊆ inversions U V := by
  intro z hz
  obtain ⟨hm,hl⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hm,lt_of_not_ge fun hh => (not_lt_of_ge (hf hh)) hl⟩

private theorem sq_min (u v : Fin k → ℕ) (L : ℕ) (hL : ∀ b, u b ≤ L) :
    (∑ b, min (u b) (v b))^2 ≤ L*(∑ b, min (u b) (v b))+
      2*∑ b, ∑ d, if b<d then u b*v d else 0 := by
  let w (b : Fin k) := min (u b) (v b)
  let G (b d : Fin k) := if b<d then w b*w d else 0
  have split (b d : Fin k) : w b*w d = (if d=b then w b*w b else 0)+G b d+G d b := by
    rcases lt_trichotomy b d with lt | rfl | gt
    · simp [G,lt,lt.ne',not_lt_of_ge lt.le]
    · simp [G]
    · simp [G,gt,gt.ne,not_lt_of_ge gt.le,Nat.mul_comm]
  have diag (b : Fin k) : w b*w b ≤ L*w b :=
    Nat.mul_le_mul_right (w b) ((min_le_left ..).trans (hL b))
  have sumG : (∑ b, ∑ d, G b d) ≤ ∑ b, ∑ d, if b<d then u b*v d else 0 := by
    apply sum_le_sum; intro b _
    apply sum_le_sum; intro d _
    by_cases hh : b<d
    · simpa [G,hh] using Nat.mul_le_mul (min_le_left (u b) (v b)) (min_le_right (u d) (v d))
    · simp [G,hh]
  have swap : (∑ b, ∑ d, G d b) = ∑ b, ∑ d, G b d := sum_comm
  calc
    _ = ∑ b, ∑ d, w b*w d := by
      change (∑ b,w b)^2 = _
      rw [pow_two,sum_mul]
      simp_rw [mul_sum]
    _ = ∑ b, ∑ d, ((if d=b then w b*w b else 0)+G b d+G d b) :=
      sum_congr rfl fun b _ => sum_congr rfl fun d _ => split b d
    _ = (∑ b, w b*w b)+2*∑ b,∑ d,G b d := by
      simp_rw [sum_add_distrib]
      simp [swap,two_mul,add_assoc]
    _ ≤ (∑ b, L*w b)+2*∑ b,∑ d,if b<d then u b*v d else 0 :=
      Nat.add_le_add (sum_le_sum fun b _ => diag b) (Nat.mul_le_mul_left _ sumG)
    _ = _ := by rw [←mul_sum]

noncomputable def pairCopies (M : Rect n n) (q : Pair n) : ℕ :=
  if q.1<q.2 then (inversions (orient M q.1 q.2) (orient M q.2 q.1)).card else 0

theorem sum_pairCopies (M : Rect n n) :
    (∑ q, pairCopies M q) = (patternCopies diagonalRep M).card := by
  classical
  have single (q : Pair n) : pairCopies M q =
      (univ.filter (fun p => patternCopy diagonalRep M p q)).card := by
    by_cases h : q.1<q.2
    · simp only [pairCopies,if_pos h]
      congr 1
      ext p
      simp [inversions,orient,patternCopy,diagonalRep,bitMatches,h]
      tauto
    · simp [pairCopies,patternCopy,h]
  simp_rw [single]
  calc
    _ = ∑ q, ∑ p, if patternCopy diagonalRep M p q then (1:ℕ) else 0 := by simp
    _ = ∑ p, ∑ q, if patternCopy diagonalRep M p q then (1:ℕ) else 0 := sum_comm
    _ = _ := by simpa [patternCopies] using (card_proj (patternCopy diagonalRep M))

noncomputable def pairMinority (f : Fin n → Fin k) (M : Rect n n) (q : Pair n) :=
  if q.1<q.2 then ∑ b, min (inBlock f (orient M q.1 q.2) b).card
      (inBlock f (orient M q.2 q.1) b).card else 0

theorem minority_square (f : Fin n → Fin k) (hf : Monotone f) {L : ℕ}
    (hL : ∀ b, (fiber f b).card ≤ L) (M : Rect n n) (q : Pair n) :
    (pairMinority f M q)^2 ≤ L*pairMinority f M q+2*pairCopies M q := by
  classical
  by_cases hq : q.1<q.2
  · simp only [pairMinority,pairCopies,if_pos hq]
    let U := orient M q.1 q.2
    let V := orient M q.2 q.1
    have hh (b : Fin k) : (inBlock f U b).card ≤ L := by
      apply le_trans _ (hL b)
      exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    have hm := sq_min (fun b => (inBlock f U b).card) (fun b => (inBlock f V b).card) L hh
    rw [←between_card] at hm
    exact hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (card_le_card (between_le f hf U V))) _)
  · simp [pairCopies,pairMinority,hq]

/-- The loss from disagreements of both orientations within row blocks. -/
theorem minority_aggregate (f : Fin n → Fin k) (hf : Monotone f) {L : ℕ}
    (hL : ∀ b, (fiber f b).card ≤ L) (M : Rect n n) :
    ((∑ q, pairMinority f M q : ℕ):ℝ) ≤ (n:ℝ)^2*L+
      2*(n:ℝ)*Real.sqrt ((patternCopies diagonalRep M).card:ℝ) := by
  classical
  let excess (q : Pair n) := pairMinority f M q - L
  have eSq (q : Pair n) : (excess q)^2 ≤ 2*pairCopies M q := by
    have hh := minority_square f hf hL M q
    by_cases hq : L ≤ pairMinority f M q
    · have he : excess q + L = pairMinority f M q := Nat.sub_add_cancel hq
      rw [←he] at hh
      nlinarith only [hh, Nat.zero_le (excess q*L)]
    · simp [excess,Nat.sub_eq_zero_of_le (le_of_not_ge hq)]
  have agg : (∑ q,excess q)^2 ≤ 2*n^2*(patternCopies diagonalRep M).card := by
    calc
      _ ≤ univ.card*∑ q,(excess q)^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ univ.card*∑ q,2*pairCopies M q := Nat.mul_le_mul_left _ (sum_le_sum fun q _ => eSq q)
      _ = _ := by rw [←mul_sum,sum_pairCopies]; simp [Fintype.card_prod]; ring
  have re : ((∑ q,excess q : ℕ):ℝ) ≤ 2*n*Real.sqrt ((patternCopies diagonalRep M).card:ℝ) := by
    have ar : ((∑ q,excess q : ℕ):ℝ)^2 ≤ 2*(n:ℝ)^2*((patternCopies diagonalRep M).card:ℝ) := by
      exact_mod_cast agg
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [ar,show 0 ≤ (n:ℝ)^2*((patternCopies diagonalRep M).card:ℝ) by positivity]
  have tot : (∑ q,pairMinority f M q) ≤ n^2*L+∑ q,excess q := by
    calc
      _ ≤ ∑ q : Pair n, (L+excess q) := sum_le_sum fun q _ => by dsimp [excess]; omega
      _ = _ := by simp [sum_add_distrib,Fintype.card_prod,pow_two]
  have tr : ((∑ q,pairMinority f M q : ℕ):ℝ) ≤ (n:ℝ)^2*L+((∑ q,excess q : ℕ):ℝ) := by
    exact_mod_cast tot
  linarith only [re,tr]

end CornerRemoval.Identity.Blocks
