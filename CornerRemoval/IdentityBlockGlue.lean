import CornerRemoval.IdentityBlocks
import CornerRemoval.IdentityWeights

/-! Assemble repairs from compact row blocks and compare their copy counts. -/
namespace CornerRemoval.Identity.Blocks
open Orbit Finset
variable {n k : ℕ}

def rowEquiv (f : Fin n → Fin k) : (Σ b, Fin (fiber f b).card) ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun b => ((fiber f b).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i => by simp [fiber])))).trans (Equiv.sigmaFiberEquiv f)

@[simp] theorem rowEquiv_apply (f : Fin n → Fin k) (b : Fin k) (j : Fin (fiber f b).card) :
    rowEquiv f ⟨b,j⟩ = (fiber f b).orderEmbOfFin rfl j := rfl

theorem row_label (f : Fin n → Fin k) (b : Fin k) (j : Fin (fiber f b).card) :
    f ((fiber f b).orderEmbOfFin rfl j) = b :=
  (mem_filter.mp ((fiber f b).orderEmbOfFin_mem rfl j)).2

def glue (f : Fin n → Fin k) (B : ∀ b, Rect (fiber f b).card n) : Rect n n :=
  fun i => let z := (rowEquiv f).symm i; B z.1 z.2

@[simp] theorem restrict_glue (f : Fin n → Fin k) (B : ∀ b, Rect (fiber f b).card n) (b : Fin k) :
    restriction f (glue f B) b = B b := by
  funext i c
  change (let z := (rowEquiv f).symm (rowEquiv f ⟨b,i⟩); B z.1 z.2 c) = B b i c
  exact congrArg (fun z : Σ b, Fin (fiber f b).card => B z.1 z.2 c)
    ((rowEquiv f).symm_apply_apply ⟨b,i⟩)

theorem restriction_plus (f : Fin n → Fin k) (M : Rect n n) (b : Fin k) (c d : Fin n) :
    plusCount (restriction f M b) c d = (inBlock f (orient M c d) b).card := by
  classical
  let S := fiber f b
  let loc := univ.filter (fun i : Fin S.card => restriction f M b i c ∧ ¬ restriction f M b i d)
  have hmap : loc.map (S.orderEmbOfFin rfl).toEmbedding = inBlock f (orient M c d) b := by
    ext i
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      have bits := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,bits⟩,row_label f b j⟩
    · intro h
      obtain ⟨hm,hl⟩ := mem_filter.mp h
      have hmem : i ∈ S := mem_filter.mpr ⟨mem_univ _,hl⟩
      let z : ↥S := ⟨i,hmem⟩
      let j := (S.orderIsoOfFin rfl).symm z
      have hji : S.orderEmbOfFin rfl j = i := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply z)
      refine mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,?_⟩,hji⟩
      change M (S.orderEmbOfFin rfl j) c ∧ ¬ M (S.orderEmbOfFin rfl j) d
      simpa [hji] using (mem_filter.mp hm).2
  rw [←hmap,card_map]
  rfl

theorem total_minority (f : Fin n → Fin k) (M : Rect n n) :
    (∑ b, minorityMass (restriction f M b)) = ∑ q, pairMinority f M q := by
  classical
  let term (b : Fin k) (q : Pair n) := min (inBlock f (orient M q.1 q.2) b).card
    (inBlock f (orient M q.2 q.1) b).card
  have h (b : Fin k) : minorityMass (restriction f M b) =
      ∑ q : Pair n, if q.1<q.2 then term b q else 0 := by
    simp [minorityMass,Fintype.sum_prod_type,term,restriction_plus,sum_filter]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  by_cases hq : q.1<q.2 <;> simp [pairMinority,term,hq]

theorem label_card (f : Fin n → Fin k) : (∑ b, (fiber f b).card) = n := by
  simpa [fiber] using sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n)) univ f

theorem cost_split (f : Fin n → Fin k) (M A : Rect n n) :
    cost M A = ∑ b, cost (restriction f M b) (restriction f A b) := by
  classical
  have decomp {r : ℕ} (X Y : Rect r n) : cost X Y =
      ∑ i, ∑ c, if ¬(X i c ↔ Y i c) then 1 else 0 := by
    rw [cost,mismatches,card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  rw [decomp]
  simp_rw [decomp]
  let w (i : Fin n) := ∑ c, if ¬(M i c ↔ A i c) then (1:ℕ) else 0
  have he := (rowEquiv f).sum_comp w
  rw [Fintype.sum_sigma] at he
  exact he.symm

theorem copy_le_of_blocks (f : Fin n → Fin k) (hf : Monotone f) (M A : Rect n n)
    (chain : ∀ i j, f i=f j → i≤j → ∀ c, A i c → A j c)
    (dir : ∀ b c d, plusCount (restriction f A b) c d ≤ plusCount (restriction f M b) c d) :
    (patternCopies diagonalRep A).card ≤ (patternCopies diagonalRep M).card := by
  classical
  rw [←sum_pairCopies,←sum_pairCopies]
  apply sum_le_sum
  intro q _
  by_cases hq : q.1<q.2
  · simp only [pairCopies,if_pos hq]
    have drop (z : Pair n) (hz : z ∈ inversions (orient A q.1 q.2) (orient A q.2 q.1)) :
        z ∈ between f (orient A q.1 q.2) (orient A q.2 q.1) := by
      obtain ⟨hm,hr⟩ := mem_filter.mp hz
      obtain ⟨hi,hj⟩ := mem_product.mp hm
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨hm,lt_of_le_of_ne (hf hr.le) ?_⟩
      intro he
      exact hj'.2 (chain _ _ he hr.le _ hi'.1)
    have minor (b : Fin k) (c d : Fin n) : (inBlock f (orient A c d) b).card ≤
        (inBlock f (orient M c d) b).card := by simpa only [restriction_plus] using dir b c d
    apply (card_le_card (fun z hz => drop z hz)).trans
    apply le_trans _ (card_le_card (between_le f hf (orient M q.1 q.2) (orient M q.2 q.1)))
    rw [between_card,between_card]
    apply sum_le_sum; intro b _
    apply sum_le_sum; intro d _
    split_ifs <;> first | exact Nat.mul_le_mul (minor ..) (minor ..) | rfl
  · simp [pairCopies,hq]

end CornerRemoval.Identity.Blocks
