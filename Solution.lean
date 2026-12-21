module

public import DPDSets

/-!
# Distance pattern distinguishing sets

The two conclusions of `DPDQuestions.proof` give the statements below
after unfolding the definitions of the distance patterns and the two properties.
-/

public section

open SimpleGraph

namespace DPDSets

theorem exists_regular : ∀ k : ℕ, 3 ≤ k → ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.Connected ∧ (∀ v, (G.neighborSet v).ncard = k) ∧
      ∃ M : Finset V, M.Nonempty ∧ Function.Injective fun u : V ↦ M.image (G.dist u) :=
  DPDQuestions.proof.1

theorem excess_unbounded : ∀ c : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.Connected ∧
      (∃ M : Finset V, M.Nonempty ∧ Function.Injective fun u : V ↦ M.image (G.dist u)) ∧
      ∀ M : Finset V, (M.Nonempty ∧ Function.Injective fun u : V ↦ M.image (G.dist u)) →
        G.diam + c < M.card :=
  DPDQuestions.proof.2

end DPDSets
