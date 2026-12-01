import CornerRemoval.CornerOrbit
import CornerRemoval.Projections
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A direct estimate for the six constant or striped patterns using two
successive one-dimensional inversion covers. -/
namespace CornerRemoval.Orbit
open Finset

def rowPattern (a b : Bool) : Pattern := fun _ c => if c then b else a

private theorem word_repair {n : ℕ} (f : Fin n → Bool) (a b : Bool) (K : Finset (Fin n))
    (hit : ∀ c d, f c = a → f d = b → c < d → c ∈ K ∨ d ∈ K) :
    ∃ g : Fin n → Bool, (∀ c ∉ K, g c = f c) ∧
      ∀ c d, c < d → g c = a → g d ≠ b := by
  classical
  by_cases hab : a = b
  · subst b
    let g (c : Fin n) := if c ∈ K then !a else f c
    refine ⟨g, fun c hc => by simp [g,hc], ?_⟩
    intro c d hcd hc hd
    have hcm : c ∉ K := by intro h; cases a <;> simp_all [g]
    have hdm : d ∉ K := by intro h; cases a <;> simp_all [g]
    exact (hit c d (by simpa [g,hcm] using hc) (by simpa [g,hdm] using hd) hcd).elim hcm hdm
  · let up (d : Fin n) := ∃ c, c ≤ d ∧ c ∉ K ∧ f c = a
    let g (d : Fin n) := if up d then a else b
    refine ⟨g, ?_, ?_⟩
    · intro d hd
      by_cases ha : f d = a
      · have h := show up d from ⟨d,le_rfl,hd,ha⟩
        simp [g,h,ha]
      · have hb : f d = b := by cases a <;> cases b <;> cases h : f d <;> simp_all
        have hu : ¬ up d := by
          rintro ⟨c,hcd,hc,hca⟩
          have hlt : c < d := lt_of_le_of_ne hcd fun e => ha (e ▸ hca)
          exact (hit c d hca hb hlt).elim hc hd
        simp [g,hu,hb]
    · intro c d hcd hc hd
      have hu : up c := by by_contra hn; simp [g,hn,Ne.symm hab] at hc
      obtain ⟨z,hzc,hz,hza⟩ := hu
      have hd' : up d := ⟨z,hzc.trans hcd.le,hz,hza⟩
      simp [g,hd',hab] at hd

private theorem row_claims {n : ℕ} (M : Rect n n) (a b : Bool) :
    ∃ W Z : ℕ,
      (patternDistance (rowPattern a b) M)^2 ≤ 4*n*W ∧
      W ≤ n^2+Z ∧ Z^2 ≤ 4*n^2*(patternCopies (rowPattern a b) M).card := by
  classical
  let f (i c : Fin n) := decide (M i c)
  let X (i : Fin n) := univ.filter fun c => f i c = a
  let Y (i : Fin n) := univ.filter fun c => f i c = b
  let rows (q : Pair n) := univ.filter fun i => q.1 < q.2 ∧ f i q.1 = a ∧ f i q.2 = b
  have hm (v : Bool) (i c : Fin n) : bitMatches v (M i c) ↔ f i c = v := by
    cases v <;> simp [bitMatches,f]
  obtain ⟨K,hK,_,costK⟩ := cover_family X Y
  obtain ⟨V,hV,_,costV⟩ := cover_family rows rows
  have hh (i c d : Fin n) (hc : f i c = a) (hd : f i d = b) (hcd : c < d) :
      c ∈ K i ∨ d ∈ K i :=
    hK i c (mem_filter.mpr ⟨mem_univ _,hc⟩) d (mem_filter.mpr ⟨mem_univ _,hd⟩) hcd
  choose g agree avoid using fun i => word_repair (f i) a b (K i) (hh i)
  let B : Rect n n := fun i c => g i c = true
  have hmb (v : Bool) (i c : Fin n) : bitMatches v (B i c) ↔ g i c = v := by
    cases v <;> simp [bitMatches,B]
  have hf : patternFree (rowPattern a b) B := by
    rintro p q ⟨_,hcd,ha,hb,_,_⟩
    exact avoid p.1 q.1 q.2 hcd ((hmb a _ _).mp ha) ((hmb b _ _).mp hb)
  have hsub : mismatches M B ⊆ univ.biUnion (fun i => ({i} : Finset (Fin n)) ×ˢ K i) := by
    rintro ⟨i,c⟩ hz
    have hc : c ∈ K i := by
      by_contra h
      apply mem_mismatches.mp hz
      simp [B,agree i c h,f]
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,hc⟩⟩
  have hdist : patternDistance (rowPattern a b) M ≤ ∑ i, (K i).card := by
    apply (pattern_le_cost _ M B hf).trans
    apply (card_le_card hsub).trans
    simpa using (card_biUnion_le (s := (univ : Finset (Fin n))) (t := fun i => {i} ×ˢ K i))
  have rowpairs : ∑ i, (inversions (X i) (Y i)).card = ∑ q, (rows q).card := by
    calc
      _ = ∑ i, ∑ q : Pair n, if q.1 < q.2 ∧ f i q.1 = a ∧ f i q.2 = b then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        have eq : inversions (X i) (Y i) = univ.filter (fun q : Pair n =>
            q.1 < q.2 ∧ f i q.1 = a ∧ f i q.2 = b) := by
          ext q; simp [inversions,X,Y]; tauto
        simp [eq]
      _ = _ := by rw [sum_comm]; simp [rows]
  have hpairs : ∑ q, (inversions (rows q) (rows q)).card =
      (patternCopies (rowPattern a b) M).card := by
    have hfib (q : Pair n) : inversions (rows q) (rows q) =
        univ.filter fun p => patternCopy (rowPattern a b) M p q := by
      ext p
      simp [inversions,rows,patternCopy,rowPattern,hm]; tauto
    simp_rw [hfib]
    calc
      _ = ∑ q, ∑ p, if patternCopy (rowPattern a b) M p q then (1:ℕ) else 0 := by simp
      _ = ∑ p, ∑ q, if patternCopy (rowPattern a b) M p q then (1:ℕ) else 0 := sum_comm
      _ = _ := by simpa [patternCopies] using (card_proj (patternCopy (rowPattern a b) M))
  have each (q : Pair n) : (rows q).card ≤ 1 + (V q).card := by
    have hle : (rows q \ V q).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨hir,hiv⟩ := mem_sdiff.mp hi
      obtain ⟨hjr,hjv⟩ := mem_sdiff.mp hj
      rcases lt_trichotomy i j with lt | eq | gt
      · exact ((hV q i hir j hjr lt).elim hiv hjv).elim
      · exact eq
      · exact ((hV q j hjr i hir gt).elim hjv hiv).elim
    have hsub' : rows q ⊆ (rows q \ V q) ∪ V q := by
      intro i hi
      by_cases h : i ∈ V q
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
    exact (card_le_card hsub').trans ((card_union_le ..).trans (Nat.add_le_add_right hle _))
  rw [rowpairs] at costK
  rw [hpairs] at costV
  refine ⟨∑ q, (rows q).card, ∑ q, (V q).card,
    (Nat.pow_le_pow_left hdist 2).trans (by simpa using costK), ?_,
    by simpa [Fintype.card_prod,pow_two] using costV⟩
  calc
    _ ≤ ∑ q, (1 + (V q).card) := sum_le_sum fun q _ => each q
    _ = _ := by simp [sum_add_distrib,Fintype.card_prod,pow_two]

private theorem numerical_bound (n d w z N : ℝ) (hn : 0 < n)
    (hw : 0 ≤ w) (hN : 1 ≤ N) (hN' : N ≤ n^4)
    (h1 : d^2 ≤ 4*n*w) (h2 : w ≤ n^2+z) (h3 : z^2 ≤ 4*n^2*N) :
    ((d/n^2)/4)^8 ≤ N/n^4 := by
  have addSq (u v : ℝ) : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
  have hw' : w^2 ≤ 2*(n^4+4*n^2*N) := by
    calc
      _ ≤ (n^2+z)^2 := pow_le_pow_left₀ hw h2 2
      _ ≤ 2*((n^2)^2+z^2) := addSq .. 
      _ ≤ 2*(n^4+4*n^2*N) := by nlinarith only [h3]
  have hd' : d^4 ≤ 32*n^6+128*n^4*N := by
    calc
      _ = (d^2)^2 := by ring
      _ ≤ (4*n*w)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 16*n^2*w^2 := by ring
      _ ≤ 16*n^2*(2*(n^4+4*n^2*N)) := mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := by ring
  have hnf : 0 ≤ N := by linarith
  have hu : n^12 ≤ n^12*N := by simpa using mul_le_mul_of_nonneg_left hN (show 0 ≤ n^12 by positivity)
  have hv : n^8*N^2 ≤ n^12*N := by
    have := mul_le_mul_of_nonneg_left hN' (show 0 ≤ n^8*N by positivity)
    nlinarith only [this]
  have hpow : d^8 ≤ 4^8*n^12*N := by
    calc
      _ = (d^4)^2 := by ring
      _ ≤ (32*n^6+128*n^4*N)^2 := pow_le_pow_left₀ (by positivity) hd' 2
      _ ≤ 2*((32*n^6)^2+(128*n^4*N)^2) := addSq ..
      _ ≤ 4^8*n^12*N := by nlinarith only [hu,hv,show 0 ≤ n^12*N by positivity]
  rw [div_div,div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_right hpow (sq_nonneg (n^2))
  nlinarith only [hh]

/-- Quantitative removal for an ordered pattern with two identical rows. -/
theorem row_pattern_removal {n : ℕ} (hn : 2 ≤ n) (M : Rect n n) (a b : Bool) :
    (((patternDistance (rowPattern a b) M:ℝ)/(n:ℝ)^2)/4)^8 ≤
      ((patternCopies (rowPattern a b) M).card:ℝ)/(n:ℝ)^4 := by
  classical
  let Q := rowPattern a b
  let N := (patternCopies Q M).card
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  by_cases h0 : N = 0
  · have hf : patternFree Q M := by
      intro p q hp
      have hc : (p,q) ∈ patternCopies Q M := mem_filter.mpr ⟨mem_univ _,hp⟩
      have he := Finset.card_eq_zero.mp h0
      simp [he] at hc
    have hd : patternDistance Q M = 0 := Nat.eq_zero_of_le_zero (by simpa using pattern_le_cost Q M M hf)
    change (((patternDistance Q M:ℝ)/_)/4)^8 ≤ (N:ℝ)/_
    simp [hd,h0]
  obtain ⟨W,Z,h1,h2,h3⟩ := row_claims M a b
  have hbound : N ≤ n^4 := by
    simpa [N,Fintype.card_prod,pow_succ,Nat.mul_assoc] using (patternCopies Q M).card_le_univ
  apply numerical_bound n _ W Z N hn' (by positivity)
  · exact_mod_cast (by omega : 1 ≤ N)
  · exact_mod_cast hbound
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3

theorem constant_removal : PolynomialRemoval constantRep := by
  have heq : constantRep = rowPattern false false := by funext i j; cases j <;> rfl
  rw [heq]
  exact ⟨4,by norm_num,8,by decide,fun hn M => row_pattern_removal hn M false false⟩

theorem stripe_removal : PolynomialRemoval stripeRep := by
  have heq : stripeRep = transposeComplementPattern true false (rowPattern false true) := by
    funext i j; cases i <;> rfl
  rw [heq]
  apply removal_symm
  exact ⟨4,by norm_num,8,by decide,fun hn M => row_pattern_removal hn M false true⟩

end CornerRemoval.Orbit
