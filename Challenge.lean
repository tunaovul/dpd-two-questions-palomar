module

public import Mathlib

/-!
# Distance pattern distinguishing sets

A nonempty set of vertices distinguishes all vertices when their sets of
distances to it are pairwise distinct. We ask about regular graphs admitting
such a set and the size of every such set relative to the diameter.
-/

@[expose] public section

open SimpleGraph

namespace DPDSets

theorem exists_regular : ∀ k : ℕ, 3 ≤ k → ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.Connected ∧ (∀ v, (G.neighborSet v).ncard = k) ∧
      ∃ M : Finset V, M.Nonempty ∧ Function.Injective fun u : V ↦ M.image (G.dist u) := by
  sorry

theorem excess_unbounded : ∀ c : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.Connected ∧
      (∃ M : Finset V, M.Nonempty ∧ Function.Injective fun u : V ↦ M.image (G.dist u)) ∧
      ∀ M : Finset V, (M.Nonempty ∧ Function.Injective fun u : V ↦ M.image (G.dist u)) →
        G.diam + c < M.card := by
  sorry

end DPDSets
