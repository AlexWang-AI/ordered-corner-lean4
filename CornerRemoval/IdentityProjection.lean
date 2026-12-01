import CornerRemoval.CornerOrbit
import CornerRemoval.Projections

namespace CornerRemoval.Identity
open Finset Orbit

theorem diag_copy_iff {r c : ℕ} {M : Rect r c} {p : Pair r} {q : Pair c} :
    patternCopy diagonalRep M p q ↔ p.1 < p.2 ∧ q.1 < q.2 ∧
      M p.1 q.1 ∧ ¬ M p.1 q.2 ∧ ¬ M p.2 q.1 ∧ M p.2 q.2 := by
  simp [patternCopy,diagonalRep,bitMatches]

theorem diag_projection {n : ℕ} (A : Rect n n) :
    ∃ V : Pair n → Finset (Fin n),
      (∀ p q, patternCopy diagonalRep A p q → q.1 ∈ V p ∨ q.2 ∈ V p) ∧
      (∑ p, (V p).card)^2 ≤ 4 * n^2 * (patternCopies diagonalRep A).card := by
  classical
  let plus (p : Pair n) := univ.filter (fun c => p.1 < p.2 ∧ A p.1 c ∧ ¬ A p.2 c)
  let minus (p : Pair n) := univ.filter (fun c => ¬ A p.1 c ∧ A p.2 c)
  obtain ⟨V,hV,_,hs⟩ := cover_family plus minus
  refine ⟨V,?_,?_⟩
  · intro p q h
    obtain ⟨hr,hc,h1,h2,h3,h4⟩ := diag_copy_iff.mp h
    exact hV p _ (mem_filter.mpr ⟨mem_univ _,hr,h1,h3⟩)
      _ (mem_filter.mpr ⟨mem_univ _,h2,h4⟩) hc
  · have eqv (p : Pair n) : inversions (plus p) (minus p) =
        univ.filter (patternCopy diagonalRep A p) := by
      ext q
      rw [Finset.mem_filter]
      simp [inversions,plus,minus,diag_copy_iff]
      tauto
    simp_rw [eqv] at hs
    rw [card_proj] at hs
    simpa [patternCopies,Fintype.card_prod,pow_two] using hs

theorem pullback_cost {n : ℕ} (e : Equiv.Perm (Fin n)) (A H : Rect n n) :
    cost (fun i c => A (e i) c) (fun i c => H (e i) c) = cost A H := by
  classical
  apply card_bijective (e.prodCongr (Equiv.refl (Fin n))) (Equiv.bijective _)
  rintro ⟨i,c⟩
  simp only [mem_mismatches]
  rfl

theorem pullback_free {n k : ℕ} (e : Equiv.Perm (Fin n)) (f : Fin n → Fin k)
    (hf : Monotone f) (he : ∀ i, f (e i) = f i) (H : Rect n n)
    (hfree : patternFree diagonalRep H)
    (nested : ∀ i j, i ≤ j → f i = f j → ∀ c, H i c → H j c) :
    patternFree diagonalRep (fun i c => H (e i) c) := by
  intro p q hp
  obtain ⟨hij,hcd,h1,h2,h3,h4⟩ := diag_copy_iff.mp hp
  by_cases h : f p.1 = f p.2
  · have eqv : f (e p.1) = f (e p.2) := by simpa [he] using h
    rcases le_total (e p.1) (e p.2) with hle|hle
    · exact h3 (nested _ _ hle eqv _ h1)
    · exact h2 (nested _ _ hle eqv.symm _ h4)
  · have hflt : f p.1 < f p.2 := lt_of_le_of_ne (hf hij.le) h
    have hel : e p.1 < e p.2 := by
      by_contra! hh
      have hc := hf hh
      simp only [he] at hc
      exact hflt.not_ge hc
    exact hfree (e p.1,e p.2) q (diag_copy_iff.mpr ⟨hel,hcd,h1,h2,h3,h4⟩)

end CornerRemoval.Identity
