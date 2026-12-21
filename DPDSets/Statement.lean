module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-! The two statements, in plain Mathlib. The vertex type is finite and the graph connected, so
distances and the diameter are the usual ones. -/

@[expose] public section

namespace DPDQuestions

/-- `M` is a distance pattern distinguishing set (DPD-set) of `G` if `M` is nonempty and the distance
patterns `{dist(u, v) : v ∈ M}` of the vertices `u` of `G` are pairwise distinct. -/
def IsDPDSet {V : Type} (G : SimpleGraph V) (M : Finset V) : Prop :=
  M.Nonempty ∧ Function.Injective fun u : V ↦ M.image (G.dist u)

/-- A finite connected `k`-regular graph with a DPD-set exists for every `k ≥ 3`. -/
def regular : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.Connected ∧ (∀ v, (G.neighborSet v).ncard = k) ∧ ∃ M, IsDPDSet G M

/-- The smallest DPD-set can exceed the diameter by any amount. -/
def excess : Prop :=
  ∀ c : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.Connected ∧ (∃ M, IsDPDSet G M) ∧ ∀ M, IsDPDSet G M → G.diam + c < M.card

def statement : Prop := regular ∧ excess

end DPDQuestions
