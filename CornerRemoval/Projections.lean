import CornerRemoval.Basic
import CornerRemoval.Inversions

namespace CornerRemoval
open Finset

theorem cover_family {ι α : Type*} [Fintype ι] [LinearOrder α]
    (A B : ι → Finset α) :
    ∃ K : ι → Finset α,
      (∀ i a, a ∈ A i → ∀ b ∈ B i, a < b → a ∈ K i ∨ b ∈ K i) ∧
      (∀ i, (K i).card ≤ 2 * Nat.sqrt (inversions (A i) (B i)).card) ∧
      (∑ i, (K i).card)^2 ≤ 4 * Fintype.card ι * ∑ i, (inversions (A i) (B i)).card := by
  classical
  choose K hK hk using fun i => inversion_cover (A i) (B i)
  refine ⟨K,hK,hk,?_⟩
  have bound (i : ι) : (K i).card ^ 2 ≤ 4 * (inversions (A i) (B i)).card := by
    calc
      _ ≤ (2 * Nat.sqrt (inversions (A i) (B i)).card)^2 := Nat.pow_le_pow_left (hk i) 2
      _ = 4 * (Nat.sqrt (inversions (A i) (B i)).card)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.sqrt_le' _)
  calc
    _ ≤ univ.card * ∑ i, (K i).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ univ.card * ∑ i, 4 * (inversions (A i) (B i)).card :=
      Nat.mul_le_mul_left _ (sum_le_sum fun i _ => bound i)
    _ = _ := by rw [← mul_sum]; simp; ring

theorem card_proj {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [DecidableRel P] :
    (∑ x, (univ.filter (P x)).card) =
      (univ.filter (fun p : α × β => P p.1 p.2)).card := by
  classical
  calc
    _ = ∑ x, ∑ y, if P x y then (1 : ℕ) else 0 := by simp
    _ = ∑ w : α × β, if P w.1 w.2 then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type' (fun x y => if P x y then (1 : ℕ) else 0)).symm
    _ = _ := by simp

private noncomputable def rowA {r c : ℕ} (M : Rect r c) (p : Pair r) : Finset (Fin c) := by
  classical exact univ.filter fun x => p.1 < p.2 ∧ M p.1 x ∧ M p.2 x
private noncomputable def rowB {r c : ℕ} (M : Rect r c) (p : Pair r) : Finset (Fin c) := by
  classical exact univ.filter fun x => ¬ M p.1 x ∧ M p.2 x
private noncomputable def colA {r c : ℕ} (M : Rect r c) (q : Pair c) : Finset (Fin r) := by
  classical exact univ.filter fun x => q.1 < q.2 ∧ M x q.1 ∧ ¬ M x q.2
private noncomputable def colB {r c : ℕ} (M : Rect r c) (q : Pair c) : Finset (Fin r) := by
  classical exact univ.filter fun x => M x q.1 ∧ M x q.2

private theorem row_fiber {r c : ℕ} (M : Rect r c) (p : Pair r) :
    inversions (rowA M p) (rowB M p) = by classical exact univ.filter (IsCopy M p) := by
  classical ext q; simp [inversions,rowA,rowB,IsCopy]; tauto

private theorem col_fiber {r c : ℕ} (M : Rect r c) (q : Pair c) :
    inversions (colA M q) (colB M q) = by classical exact univ.filter (fun p => IsCopy M p q) := by
  classical
  ext p
  change _ ↔ p ∈ (univ : Finset (Pair r)).filter (fun v => IsCopy M v q)
  rw [Finset.mem_filter]
  simp [inversions,colA,colB,IsCopy]
  tauto

theorem row_projection {r c : ℕ} (M : Rect r c) :
    ∃ K : Pair r → Finset (Fin c),
      (∀ p q, IsCopy M p q → q.1 ∈ K p ∨ q.2 ∈ K p) ∧
      (∀ p, ¬ p.1 < p.2 → K p = ∅) ∧
      (∑ p, (K p).card)^2 ≤ 4 * r^2 * (copies M).card := by
  classical
  obtain ⟨K,hK,hEach,hSum⟩ := cover_family (rowA M) (rowB M)
  refine ⟨K, ?_, ?_, ?_⟩
  · rintro p q ⟨hr,hc,h1,h2,h3,h4⟩
    exact hK p _ (by simpa [rowA] using And.intro hr (And.intro h1 h3))
      _ (by simpa [rowB] using And.intro h2 h4) hc
  · intro p hp
    simpa [rowA,inversions,hp] using hEach p
  · simp_rw [row_fiber] at hSum
    rw [card_proj] at hSum
    simpa [copies,Fintype.card_prod,pow_two] using hSum

theorem column_projection {r c : ℕ} (M : Rect r c) :
    ∃ V : Pair c → Finset (Fin r),
      (∀ p q, IsCopy M p q → p.1 ∈ V q ∨ p.2 ∈ V q) ∧
      (∑ q, (V q).card)^2 ≤ 4 * c^2 * (copies M).card := by
  classical
  obtain ⟨V,hV,_,hSum⟩ := cover_family (colA M) (colB M)
  refine ⟨V, ?_, ?_⟩
  · rintro p q ⟨hr,hc,h1,h2,h3,h4⟩
    exact hV q _ (by simpa [colA] using And.intro hc (And.intro h1 h2))
      _ (by simpa [colB] using And.intro h3 h4) hr
  · simp_rw [col_fiber] at hSum
    have he : (∑ q, (univ.filter (fun p => IsCopy M p q)).card) = (copies M).card := by
      calc
        _ = ∑ q, ∑ p, if IsCopy M p q then (1 : ℕ) else 0 := by simp
        _ = ∑ p, ∑ q, if IsCopy M p q then (1 : ℕ) else 0 := sum_comm
        _ = (copies M).card := by simpa [copies] using (card_proj (IsCopy M))
    rw [he] at hSum
    simpa [Fintype.card_prod,pow_two] using hSum

end CornerRemoval
