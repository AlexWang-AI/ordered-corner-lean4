import CornerRemoval.IdentityBlockGlue
import CornerRemoval.IdentityWeighted

/-! Sorted row-block repairs retain the original copy budget at an explicit
global edit cost, charged in original row coordinates. -/
namespace CornerRemoval.Identity.Blocks
open Orbit Finset
variable {n k : ℕ}

theorem sorted_block_repair (f : Fin n → Fin k) (hf : Monotone f) {L : ℕ}
    (hL : ∀ b, (fiber f b).card ≤ L) (M : Rect n n) :
    ∃ (A : Rect n n) (e : Equiv.Perm (Fin n)),
      (∀ i, f (e i) = f i) ∧
      (∀ i j, f i=f j → i≤j → ∀ c, A i c → A j c) ∧
      (patternCopies diagonalRep A).card ≤ (patternCopies diagonalRep M).card ∧
      (cost M (fun i c => A (e i) c):ℝ)^2 ≤
        16*(n:ℝ)*((n:ℝ)^2*L+2*(n:ℝ)*Real.sqrt ((patternCopies diagonalRep M).card:ℝ)) := by
  classical
  choose C rank chain _weights decrease budget using fun b => weighted_chain_repair (restriction f M b)
  let E := rowEquiv f
  let H (b : Fin k) : Rect (fiber f b).card n := fun i => C b ((rank b).symm i)
  let A := glue f H
  let e := E.symm.trans ((Equiv.sigmaCongrRight rank).trans E)
  have evalE (b : Fin k) (i : Fin (fiber f b).card) : e (E ⟨b,i⟩) = E ⟨b,rank b i⟩ := by
    simp [e,Equiv.sigmaCongrRight]
  have evalA (b : Fin k) (i : Fin (fiber f b).card) (c : Fin n) :
      A (E ⟨b,i⟩) c = C b ((rank b).symm i) c := by
    change (restriction f (glue f H) b) i c = _
    rw [restrict_glue]
  have evalLabel (b : Fin k) (i : Fin (fiber f b).card) : f (E ⟨b,i⟩)=b := row_label f b i
  have nested (i j : Fin n) (hij : f i=f j) (hle : i≤j) : ∀ c, A i c → A j c := by
    obtain ⟨⟨b,u⟩,rfl⟩ := E.surjective i
    obtain ⟨⟨d,v⟩,rfl⟩ := E.surjective j
    rw [evalLabel,evalLabel] at hij
    subst d
    have huv : u≤v := ((fiber f b).orderEmbOfFin rfl).le_iff_le.mp hle
    intro c
    rw [evalA,evalA]
    exact chain b _ _ (by simpa using huv) c
  have oriented (b : Fin k) (c d : Fin n) : plusCount (restriction f A b) c d ≤
      plusCount (restriction f M b) c d := by
    change plusCount (restriction f (glue f H) b) c d ≤ _
    rw [restrict_glue]
    apply le_trans _ (decrease b c d)
    apply le_of_eq
    exact Finset.card_bijective (rank b).symm (rank b).symm.bijective
      (by intro i; simp [H])
  refine ⟨A,e,?_,nested,copy_le_of_blocks f hf M A nested oriented,?_⟩
  · intro i
    obtain ⟨⟨b,u⟩,rfl⟩ := E.surjective i
    rw [evalE,evalLabel,evalLabel]
  · let pull : Rect n n := fun i c => A (e i) c
    have restrictPull (b : Fin k) : restriction f pull b = C b := by
      funext i c
      change A (e (E ⟨b,i⟩)) c = C b i c
      rw [evalE,evalA,Equiv.symm_apply_apply]
    have es : cost M pull = ∑ b, cost (restriction f M b) (C b) := by
      rw [cost_split f M pull]
      simp only [restrictPull]
    have hp : (cost M pull)^2 ≤ 16*n*(∑ b, minorityMass (restriction f M b)) := by
      rw [es]
      have hb := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
        (f := fun b => 16*(fiber f b).card) (g := fun b => minorityMass (restriction f M b))
        (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun b _ => budget b)
      simpa only [←mul_sum,label_card] using hb
    rw [total_minority] at hp
    have hr : (cost M pull:ℝ)^2 ≤ 16*(n:ℝ)*((∑ q, pairMinority f M q : ℕ):ℝ) := by
      exact_mod_cast hp
    exact hr.trans (mul_le_mul_of_nonneg_left (minority_aggregate f hf hL M) (by positivity))

end CornerRemoval.Identity.Blocks
