import CornerRemoval.Main
import CornerRemoval.Transversal
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CornerRemoval
open Finset
open OrderedCorner

/-- All original corners use rows of index difference at most h. -/
def RowSpanAtMost {r n : ℕ} (M : Rect r n) (h : ℕ) : Prop :=
  ∀ p q, IsCopy M p q → p.2.val ≤ p.1.val + h

/-- Giraudin's span-one counting lemma, for rectangular matrices. -/
theorem span_one_copy_count {r n : ℕ} (M : Rect r n) (hs : RowSpanAtMost M 1) :
    (copies M).card ≤ n.choose 2 := by
  classical
  let f : Pair r × Pair n → Finset (Fin n) := fun w => {w.2.1, w.2.2}
  have hmem : ∀ w ∈ copies M, f w ∈ (univ : Finset (Fin n)).powersetCard 2 := by
    intro w hw
    have h := (mem_copies.mp hw).2.1
    simp [f, Finset.mem_powersetCard, ne_of_lt h]
  have hinj : ∀ a ∈ copies M, ∀ b ∈ copies M, f a = f b → a = b := by
    rintro ⟨⟨i,j⟩,⟨c,d⟩⟩ ha ⟨⟨u,v⟩,⟨e,g⟩⟩ hb he
    have hA := mem_copies.mp ha
    have hB := mem_copies.mp hb
    obtain ⟨hij,hcd,hic,hid,hjc,hjd⟩ := hA
    obtain ⟨huv,heg,hue,hug,hve,hvg⟩ := hB
    have hc : c = e ∨ c = g := by
      have hh : c ∈ f ((i,j),(c,d)) := by simp [f]
      rw [he] at hh
      simpa [f] using hh
    have hd : d = e ∨ d = g := by
      have hh : d ∈ f ((i,j),(c,d)) := by simp [f]
      rw [he] at hh
      simpa [f] using hh
    have hce : c = e := by
      rcases hc with h | h
      · exact h
      · rcases hd with h' | h' <;> subst_vars
        · exact (lt_asymm hcd heg).elim
        · exact (lt_irrefl _ hcd).elim
    have hdg : d = g := hd.resolve_left (fun hh => (ne_of_lt hcd) (hce.trans hh.symm))
    subst e
    subst g
    have hja : j.val ≤ i.val + 1 := hs (i,j) (c,d) ⟨hij,hcd,hic,hid,hjc,hjd⟩
    have hva : v.val ≤ u.val + 1 := hs (u,v) (c,d) ⟨huv,hcd,hue,hug,hve,hvg⟩
    have hie : i = u := by
      apply Fin.ext
      rcases lt_trichotomy i.val u.val with h | h | h
      · exact (by
          have hv : i < v := lt_trans h huv
          have hcross := hs (i,v) (c,d) ⟨hv,hcd,hic,hid,hve,hvg⟩
          change u.val < v.val at huv
          change v.val ≤ i.val + 1 at hcross
          omega)
      · exact h
      · exact (by
          have hj : u < j := lt_trans h hij
          have hcross := hs (u,j) (c,d) ⟨hj,hcd,hue,hug,hjc,hjd⟩
          change i.val < j.val at hij
          change j.val ≤ u.val + 1 at hcross
          omega)
    subst u
    have hjv : j = v := by
      apply Fin.ext
      change i.val < j.val at hij
      change i.val < v.val at huv
      omega
    subst v
    rfl
  calc
    (copies M).card ≤ ((univ : Finset (Fin n)).powersetCard 2).card :=
      Finset.card_le_card_of_injOn f hmem hinj
    _ = n.choose 2 := by simp

/-- Exact finite-size answer to Giraudin §8 Q4, without fractional powers. -/
theorem span_one_removal_pow {n : ℕ} (M : Rect n n) (hn : 2 ≤ n)
    (hs : RowSpanAtMost M 1) :
    (editDensity M / 9)^10 ≤ ((n.choose 2 : ℕ) : ℝ) / (n : ℝ)^4 := by
  apply (polynomial_removal hn M).trans
  unfold copyDensity
  gcongr
  exact_mod_cast span_one_copy_count M hs

/-- The exact real-valued edit bound, using the same normalization as the paper. -/
theorem span_one_removal {n : ℕ} (M : Rect n n) (hn : 2 ≤ n)
    (hs : RowSpanAtMost M 1) :
    (distance M : ℝ) ≤
      9 * (n : ℝ)^2 * ((((n.choose 2 : ℕ) : ℝ) / (n : ℝ)^4) ^ (1/10 : ℝ)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let x := editDensity M / 9
  let q := (((n.choose 2 : ℕ) : ℝ) / (n : ℝ)^4)
  have hx : 0 ≤ x := by dsimp [x, editDensity]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp : x ^ 10 ≤ q := span_one_removal_pow M hn hs
  have hh := Real.rpow_le_rpow (pow_nonneg hx 10) hp (by norm_num : (0:ℝ) ≤ 1/10)
  have hid : (x ^ 10) ^ (1/10 : ℝ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [hid] at hh
  change ((distance M : ℝ) / (n : ℝ)^2) / 9 ≤ _ at hh
  have he := (div_le_iff₀ (by norm_num : (0:ℝ) < 9)).mp hh
  have hd := (div_le_iff₀ (sq_pos_of_pos hn0)).mp he
  simpa only [q, mul_comm, mul_left_comm, mul_assoc] using hd

/-- For arbitrary matrices, one cell per copy is a transversal. -/
theorem count_transversal {r n : ℕ} (M : Rect r n) :
    ∃ T : Finset (Cell r n), Hits M T ∧ T.card ≤ (copies M).card := by
  classical
  refine ⟨(copies M).image (fun w => (w.1.1,w.2.1)), ?_, card_image_le⟩
  intro p q hp
  exact Or.inl (mem_image.mpr ⟨(p,q),mem_copies.mpr hp,rfl⟩)

/-- A copy-sparse refinement, useful for the single-copy-per-conflict regime. -/
theorem removal_from_copy_transversal {n : ℕ} (M : Rect n n) (hn : 0 < n) :
    editDensity M ≤ ((copies M).card : ℝ)/(n : ℝ)^2 +
       3 * (((copies M).card : ℝ)/(n : ℝ)^2)^(1/3 : ℝ) := by
  obtain ⟨T,hT,hcard⟩ := count_transversal M
  apply (removal_from_transversal hn M T hT).trans
  gcongr

-- A pair cover removes all corners on those two rows, without changing order.
def HasPairCovers {n : ℕ} (M : Rect n n) (k : ℕ) : Prop :=
  ∃ C : Pair n → Finset (Fin n),
    (∀ p, (C p).card ≤ k) ∧ (∀ p q, IsCopy M p q → q.1 ∈ C p ∨ q.2 ∈ C p)

private noncomputable def leftEligible {n : ℕ} (S : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) := S.filter (· ≤ c)

private noncomputable def rightEligible {n : ℕ} (S : Finset (Fin n)) (c : Fin n) :
    Finset (Fin n) := S.filter (c ≤ ·)

private theorem card_bad_left {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    (S.filter (fun c => (leftEligible S c).card ≤ k)).card ≤ k := by
  classical
  let B := S.filter (fun c => (leftEligible S c).card ≤ k)
  by_cases h : B.Nonempty
  · have hm := mem_filter.mp (max'_mem B h)
    apply (card_le_card (t := leftEligible S (B.max' h)) ?_).trans hm.2
    intro c hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1, le_max' B c hc⟩
  · change B.card ≤ k
    simp [not_nonempty_iff_eq_empty.mp h]

private theorem card_bad_right {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    (S.filter (fun c => (rightEligible S c).card ≤ k)).card ≤ k := by
  classical
  let B := S.filter (fun c => (rightEligible S c).card ≤ k)
  by_cases h : B.Nonempty
  · have hm := mem_filter.mp (min'_mem B h)
    apply (card_le_card (t := rightEligible S (B.min' h)) ?_).trans hm.2
    intro c hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1, min'_le B c hc⟩
  · change B.card ≤ k
    simp [not_nonempty_iff_eq_empty.mp h]

private theorem exists_not_mem_of_card_lt {α : Type*} [DecidableEq α]
    {A C : Finset α} (h : C.card < A.card) : ∃ a ∈ A, a ∉ C := by
  by_contra! he
  exact (not_le_of_gt h) (card_le_card he)

/-- Interleaved staircase gluing, in a division-free form valid for every
positive anchor period L. No assumption that classes are consecutive. -/
theorem interleaved_staircase_gluing_budget {n m k L : ℕ} (A : Rect n n)
    (group : ClassMap n m) (covers : HasPairCovers A k) (hL : 0 < L)
    (blank : ∀ c, group c = none → ∀ i, ¬ A i c)
    (nested : ∀ a b : Fin n, a ≤ b → group a = group b → ∀ i, A i a → A i b) :
    distance A * L ≤ n * (n * (m * (2*k))) + n * (m*(L-1)) * L := by
  classical
  obtain ⟨C,hC,cover⟩ := covers
  let S (i : Fin n) (j : Fin m) := (univ : Finset (Fin n)).filter
    (fun c => group c = some j ∧ A i c)
  let Z (i : Fin n) (j : Fin m) := (univ : Finset (Fin n)).filter
    (fun c => group c = some j ∧ ¬ A i c)
  let bad (i : Fin n) (j : Fin m) :=
    (S i j).filter (fun c => (leftEligible (S i j) c).card ≤ k) ∪
    (Z i j).filter (fun c => (rightEligible (Z i j) c).card ≤ k)
  let rowBad (i : Fin n) := (univ : Finset (Fin m)).biUnion (bad i)
  let T : Finset (Cell n n) := (univ : Finset (Fin n)).biUnion
    (fun i => (rowBad i).image (fun c => (i,c)))
  have hb (i : Fin n) (j : Fin m) : (bad i j).card ≤ 2*k := by
    calc
      _ ≤ _ := card_union_le .. 
      _ ≤ k + k := Nat.add_le_add (card_bad_left _ _) (card_bad_right _ _)
      _ = _ := by omega
  have ht : T.card ≤ n * (m * (2*k)) := by
    have hr (i : Fin n) : (rowBad i).card ≤ m * (2*k) := by
      simpa using (card_biUnion_le_card_mul univ (bad i) (2*k) (fun j _ => hb i j))
    simpa using (card_biUnion_le_card_mul (univ : Finset (Fin n))
      (fun i => (rowBad i).image (fun c => (i,c))) (m*(2*k))
      (fun i _ => card_image_le.trans (hr i)))
  obtain ⟨K,D,gap,marked,hD⟩ := Sampling.residue_sample_columns group T hL
  have badIn (i : Fin n) (j : Fin m) (c : Fin n) (h : c ∈ bad i j) : (i,c) ∈ T :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨c,mem_biUnion.mpr ⟨j,mem_univ _,h⟩,rfl⟩⟩
  have anchor_hit : ∀ (p : Pair n) (q : Pair n), IsCopy A p q → q.1 ∈ K → q.2 ∈ K →
      p.1 ∈ D ∨ p.2 ∈ D := by
    rintro ⟨i,j⟩ ⟨c,d⟩ ⟨hij,hcd,hic,hid,hjc,hjd⟩ hc hd
    by_contra! hrow
    obtain ⟨g,hg⟩ : ∃ g, group c = some g := by
      cases hh : group c with
      | none => exact (blank c hh i hic).elim
      | some g => exact ⟨g,rfl⟩
    obtain ⟨g',hg'⟩ : ∃ g', group d = some g' := by
      cases hh : group d with
      | none => exact (blank d hh j hjd).elim
      | some g' => exact ⟨g',rfl⟩
    have hci : k < (leftEligible (S i g) c).card := by
      by_contra! h
      exact hrow.1 (marked _ _ (badIn i g c (mem_union_left _
        (mem_filter.mpr ⟨by simp [S,hg,hic],h⟩))) hc)
    have hcj : k < (leftEligible (S j g) c).card := by
      by_contra! h
      exact hrow.2 (marked _ _ (badIn j g c (mem_union_left _
        (mem_filter.mpr ⟨by simp [S,hg,hjc],h⟩))) hc)
    have hdi : k < (rightEligible (Z i g') d).card := by
      by_contra! h
      exact hrow.1 (marked _ _ (badIn i g' d (mem_union_right _
        (mem_filter.mpr ⟨by simp [Z,hg',hid],h⟩))) hd)
    have hcomp : leftEligible (S i g) c ⊆ leftEligible (S j g) c ∨
        leftEligible (S j g) c ⊆ leftEligible (S i g) c := by
      by_contra! h
      obtain ⟨a,ha,ha'⟩ := not_subset.mp h.1
      obtain ⟨b,hb,hb'⟩ := not_subset.mp h.2
      simp only [leftEligible, S, mem_filter, mem_univ, true_and] at ha ha' hb hb'
      rcases le_total a b with hab | hba
      · exact hb' ⟨⟨hb.1.1,nested a b hab (ha.1.1.trans hb.1.1.symm) i ha.1.2⟩,hb.2⟩
      · exact ha' ⟨⟨ha.1.1,nested b a hba (hb.1.1.trans ha.1.1.symm) j hb.1.2⟩,ha.2⟩
    have hpre : (C (i,j)).card <
        (leftEligible (S i g) c ∩ leftEligible (S j g) c).card := by
      rcases hcomp with h | h
      · rw [inter_eq_left.mpr h]; exact (hC _).trans_lt hci
      · rw [inter_eq_right.mpr h]; exact (hC _).trans_lt hcj
    obtain ⟨a,ha,haC⟩ := exists_not_mem_of_card_lt hpre
    obtain ⟨b,hb,hbC⟩ := exists_not_mem_of_card_lt ((hC (i,j)).trans_lt hdi)
    simp only [mem_inter, leftEligible, rightEligible, S, Z, mem_filter, mem_univ,
      true_and] at ha hb
    have hjb := nested d b hb.2 (hg'.trans hb.1.1.symm) j hjd
    exact (cover (i,j) (a,b) ⟨hij,ha.1.2.trans_lt (hcd.trans_le hb.2),
      ha.1.1.2,hb.1.2,ha.2.1.2,hjb⟩).elim haC hbC
  obtain ⟨B,hfree,_,_,hcost⟩ := repair_from_anchor_rows A group K D (L-1)
    blank nested gap anchor_hit
  calc
    distance A * L ≤ (D.card*n + n*(m*(L-1)))*L :=
      Nat.mul_le_mul_right _ ((distance_le_cost A B hfree).trans hcost)
    _ = n * (D.card*L) + n*(m*(L-1))*L := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (hD.trans ht)) _

/-- Giraudin §8 Q2, staircase alternative, with a linear dependence on m. -/
theorem interleaved_staircase_gluing {n m k : ℕ} (A : Rect n n)
    (group : ClassMap n m) (covers : HasPairCovers A k)
    (blank : ∀ c, group c = none → ∀ i, ¬ A i c)
    (nested : ∀ a b : Fin n, a ≤ b → group a = group b → ∀ i, A i a → A i b) :
    (distance A : ℝ) ≤ 3 * m * n * Real.sqrt ((k : ℝ)*n) := by
  by_cases h0 : n = 0 ∨ k = 0
  · have hf : Free A := by
      intro p q h
      rcases h0 with hn | hk
      · subst n; exact Fin.elim0 p.1
      · obtain ⟨C,hC,hcover⟩ := covers
        have hem : C p = ∅ := card_eq_zero.mp (by simpa [hk] using hC p)
        simpa [hem] using hcover p q h
    rw [(distance_zero_iff A).mpr hf, Nat.cast_zero]
    positivity
  push Not at h0
  let x := Real.sqrt ((k : ℝ)*n)
  have hkn : (0:ℝ) < (k : ℝ)*n := by
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1))
  have hx : 0 < x := Real.sqrt_pos.2 hkn
  have hx2 : x*x = (k : ℝ)*n := Real.mul_self_sqrt hkn.le
  let L : ℕ := ⌈x⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr hx
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have low : x ≤ (L : ℝ) := Nat.le_ceil x
  have high : ((L-1 : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_sub (by omega : 1 ≤ L)]
    norm_num only [Nat.cast_one]
    have h := Nat.ceil_lt_add_one hx.le
    change (L : ℝ) < x + 1 at h
    linarith
  have hb := interleaved_staircase_gluing_budget A group covers hL blank nested
  have hbr : (distance A : ℝ)*L ≤
      (n : ℝ)*(n*(m*(2*(k : ℝ)))) + n*(m*((L-1 : ℕ) : ℝ))*L := by
    exact_mod_cast hb
  have hnm : 0 ≤ (n : ℝ)*m := by positivity
  have ht1 : (n : ℝ)*(n*(m*(2*(k : ℝ)))) ≤ (2*(n : ℝ)*m*x)*L := by
    calc
      _ = (2*(n : ℝ)*m*x)*x := by
        rw [show (2*(n : ℝ)*m*x)*x = (2*(n : ℝ)*m)*(x*x) by ring,hx2]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)
  have ht2 : (n : ℝ)*(m*((L-1 : ℕ) : ℝ))*L ≤ (n*m*x)*L := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high hnm) hLr.le
  apply (mul_le_mul_iff_left₀ hLr).mp
  calc
    _ ≤ _ := hbr
    _ ≤ (2*(n : ℝ)*m*x)*L+(n*m*x)*L := add_le_add ht1 ht2
    _ = _ := by change _ = (3*(m:ℝ)*n*x)*L; ring

/-- Zero every top row of an original copy. The resulting matrix is free. -/
theorem removal_le_columns_mul_copies {r n : ℕ} (M : Rect r n) :
    distance M ≤ n * (copies M).card := by
  classical
  let D := (copies M).image (fun w => w.1.1)
  have hf : Free (zeroRows M D) := by
    intro p q h
    have horig := zeroRows_inherit h
    have hin : p.1 ∈ D := mem_image.mpr ⟨(p,q),mem_copies.mpr horig,rfl⟩
    exact h.2.2.1.1 hin
  calc
    _ ≤ cost M (zeroRows M D) := distance_le_cost _ _ hf
    _ ≤ D.card * n := zeroRows_cost M D
    _ ≤ _ := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_right _ card_image_le

noncomputable def columnFiber {r n : ℕ} (M : Rect r n) (q : Pair n) : Finset (Pair r) := by
  classical exact univ.filter (fun p => IsCopy M p q)

/-- Sharp per-column-pair bound when all copies have row span at most h. -/
theorem bounded_span_column_fiber {r n : ℕ} (M : Rect r n) (h : ℕ)
    (span : RowSpanAtMost M h) (q : Pair n) :
    (columnFiber M q).card ≤ (h+1)^2/4 := by
  classical
  let A := (univ : Finset (Pair r)).filter (fun p => IsCopy M p q)
  change A.card ≤ _
  by_cases ha : A.Nonempty
  · let U := A.image (fun p => p.1.val)
    let V := A.image (fun p => p.2.val)
    let a := U.min' (ha.image _)
    let b := V.max' (ha.image _)
    obtain ⟨p,hp,hpa⟩ := mem_image.mp (min'_mem U (ha.image _))
    obtain ⟨p',hp',hp'b⟩ := mem_image.mp (max'_mem V (ha.image _))
    have hu (w : Pair r) (hw : w ∈ A) : a ≤ w.1.val :=
      min'_le U _ (mem_image_of_mem _ hw)
    have hv (w : Pair r) (hw : w ∈ A) : w.2.val ≤ b :=
      le_max' V _ (mem_image_of_mem _ hw)
    have ho (w : Pair r) (hw : w ∈ A) : w.1.val < w.2.val := (mem_filter.mp hw).2.1
    have hab : a < b := by have := hu p' hp'; have := ho p' hp'; omega
    have hspan : b ≤ a + h := by
      obtain ⟨_,hc,h1,h0,_,_⟩ := (mem_filter.mp hp).2
      obtain ⟨_,_,_,_,h2,h3⟩ := (mem_filter.mp hp').2
      have hh := span (p.1,p'.2) q ⟨by change p.1.val < p'.2.val; omega,hc,h1,h0,h2,h3⟩
      change p'.2.val ≤ p.1.val+h at hh
      omega
    have hsub : U ∪ V ⊆ Icc a b := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        exact mem_Icc.mpr ⟨hu w hw,(ho w hw).le.trans (hv w hw)⟩
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        exact mem_Icc.mpr ⟨(hu w hw).trans (ho w hw).le,hv w hw⟩
    have hd : Disjoint U V := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨w,hw,he⟩ := mem_image.mp hx
      obtain ⟨v,hv,he'⟩ := mem_image.mp hy
      have eq : w.1 = v.2 := Fin.ext (he.trans he'.symm)
      exact (mem_filter.mp hw).2.2.2.2.1 (eq ▸ (mem_filter.mp hv).2.2.2.2.2.2)
    have hsum : U.card + V.card ≤ h+1 := by
      rw [← card_union_of_disjoint hd]
      apply (card_le_card hsub).trans
      rw [Nat.card_Icc]; omega
    have hcap : A.card ≤ U.card * V.card := by
      rw [← card_product]
      exact card_le_card_of_injOn (fun w => (w.1.val,w.2.val))
        (by
          intro w hw
          exact mem_product.mpr ⟨mem_image_of_mem _ hw,mem_image_of_mem _ hw⟩)
        (by
          intro w _ v _ e
          exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
    have hprod : 4*(U.card*V.card) ≤ (h+1)^2 := by
      have hh := Nat.pow_le_pow_left hsum 2
      zify at hh ⊢
      nlinarith [sq_nonneg ((U.card : ℤ) - (V.card : ℤ))]
    exact hcap.trans ((Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using hprod))
  · simp [not_nonempty_iff_eq_empty.mp ha]

/-- Exact short-span copy bound used in the manuscript. -/
theorem bounded_span_copy_count {r n : ℕ} (M : Rect r n) (h : ℕ)
    (span : RowSpanAtMost M h) :
    (copies M).card ≤ ((h+1)^2/4) * n.choose 2 := by
  classical
  let C := (univ : Finset (Pair n)).filter (fun q => q.1 < q.2)
  have hC : C.card ≤ n.choose 2 := by
    let f : Pair n → Finset (Fin n) := fun q => {q.1,q.2}
    calc
      _ ≤ ((univ : Finset (Fin n)).powersetCard 2).card := by
        apply Finset.card_le_card_of_injOn f
        · intro q hq
          change q ∈ C at hq
          have hh := (mem_filter.mp hq).2
          simp [f, ne_of_lt hh]
        · rintro ⟨c,d⟩ hcd ⟨e,g⟩ heg h
          have h₁ : c < d := (mem_filter.mp (show (c,d) ∈ C from hcd)).2
          have h₂ : e < g := (mem_filter.mp (show (e,g) ∈ C from heg)).2
          have hc : c ∈ f (e,g) := h ▸ (by simp [f] : c ∈ f (c,d))
          have hd : d ∈ f (e,g) := h ▸ (by simp [f] : d ∈ f (c,d))
          simp only [f, mem_insert, mem_singleton] at hc hd
          have hce : c = e := by
            rcases hc with he | he
            · exact he
            · rcases hd with hd | hd
              · rw [he,hd] at h₁; exact (lt_asymm h₁ h₂).elim
              · rw [he,hd] at h₁; exact (lt_irrefl _ h₁).elim
          exact Prod.ext hce (hd.resolve_left (fun hde => (ne_of_lt h₁) (hce.trans hde.symm)))
      _ = _ := by simp
  have hsplit : (copies M).card ≤ ∑ q ∈ C, (columnFiber M q).card := by
    let blocks := C.biUnion (fun q => (columnFiber M q).image (fun p => (p,q)))
    have hsub : copies M ⊆ blocks := by
      rintro ⟨p,q⟩ h
      have hc := mem_copies.mp h
      exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_univ _,hc.2.1⟩,
        mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩⟩
    exact (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum (fun _ _ => card_image_le)))
  calc
    _ ≤ _ := hsplit
    _ ≤ ∑ q ∈ C, ((h+1)^2/4) := sum_le_sum (fun q _ => bounded_span_column_fiber M h span q)
    _ = C.card * ((h+1)^2/4) := by simp
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hC

theorem bounded_span_removal_pow {n : ℕ} (M : Rect n n) (hn : 2 ≤ n) (h : ℕ)
    (span : RowSpanAtMost M h) :
    (editDensity M/9)^10 ≤ ((((h+1)^2/4) * n.choose 2 : ℕ) : ℝ) / (n : ℝ)^4 := by
  apply (polynomial_removal hn M).trans
  unfold copyDensity
  gcongr
  exact_mod_cast bounded_span_copy_count M h span

end CornerRemoval
