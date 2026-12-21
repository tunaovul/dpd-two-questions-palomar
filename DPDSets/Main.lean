module

public import DPDSets.Statement
public import DPDSets.TheoremA
public import DPDSets.TheoremB
public import DPDSets.Seven

/-! The two statements, proved from `TheoremA.lean` and `TheoremB.lean`. -/

@[expose] public section

namespace DPDQuestions
open SimpleGraph

theorem ncard_of_regular {V : Type} (G : SimpleGraph V) [G.LocallyFinite] {k : ℕ}
    (h : G.IsRegularOfDegree k) (v : V) : (G.neighborSet v).ncard = k := by
  rw [← h v, ← G.card_neighborSet_eq_degree v, Set.ncard_eq_toFinset_card', Set.toFinset_card]

theorem regular_proof : regular := by
  intro k hk
  have h := DPD.Regular.theoremA k hk
  dsimp only at h
  generalize DPD.Regular.markers (Nat.clog 2 (k - 1)) (k - 1) = M at h
  obtain ⟨hc, hr, hd, -⟩ := h
  exact ⟨_, inferInstance, _, hc, ncard_of_regular _ hr, M, hd.nonempty, hd.inj⟩

theorem excess_proof : excess := by
  intro c
  obtain ⟨V, hV, G, hc, ⟨M0, h0⟩, hgap⟩ := DPD.Comb.unbounded c
  refine ⟨V, inferInstance, G, hc, ⟨M0, h0.nonempty, h0.inj⟩, fun M hM => ?_⟩
  have hup : DPD.number G ≤ M.card := DPD.IsDPD.upper ⟨hc, hM.1, hM.2⟩
  omega

theorem proof : statement := ⟨regular_proof, excess_proof⟩
end DPDQuestions
