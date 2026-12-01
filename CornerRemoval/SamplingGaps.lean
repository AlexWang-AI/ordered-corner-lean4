import Mathlib.Data.Nat.Basic

/-! Deterministic run bounds in the order of a single column class.
An interval of ranks is left-closed and right-open, also when it meets
the first or the last position of the class. -/
namespace CornerRemoval.Sampling

/-- If every full block contains an anchor, any run avoiding all anchors
has length at most twice the number of other positions in a full block.
Nothing is required of the last, possibly incomplete, block. -/
theorem full_block_gap {L size start stop : ℕ} (hL : 0 < L) (hend : stop ≤ size)
    {anchor : ℕ → Prop}
    (full : ∀ j, L * j + L ≤ size → ∃ k : Fin L, anchor (L * j + k))
    (missing : ∀ p, start ≤ p → p < stop → ¬ anchor p) :
    stop - start ≤ 2 * (L - 1) := by
  apply Nat.le_of_not_gt
  intro hlong
  let j := (start + L - 1) / L
  have hd : (start + L - 1) % L + L * j = start + L - 1 := Nat.mod_add_div _ _
  have hm : (start + L - 1) % L < L := Nat.mod_lt _ hL
  obtain ⟨k, hk⟩ := full j (by omega)
  exact missing _ (by omega) (by have := k.isLt; omega) hk

/-- Every run avoiding a fixed residue, including a terminal partial
block, has fewer than `L` positions. -/
theorem residue_gap {L start stop : ℕ} (hL : 0 < L) (q : Fin L)
    (missing : ∀ p, start ≤ p → p < stop → p % L ≠ q.val) :
    stop - start ≤ L - 1 := by
  apply Nat.le_of_not_gt
  intro hlong
  let j := start / L
  have hd : start % L + L * j = start := Nat.mod_add_div _ _
  have hm := Nat.mod_lt start hL
  have hq := q.isLt
  have hres (i : ℕ) : (L * i + q.val) % L = q.val := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hq]
  by_cases h : start % L ≤ q.val
  · exact missing _ (by omega) (by omega) (hres j)
  · have hs : L * (j + 1) = L * j + L := Nat.mul_succ _ _
    exact missing _ (by omega) (by omega) (hres (j + 1))

end CornerRemoval.Sampling
