module

public import Mathlib.Combinatorics.SimpleGraph.Diam

/-! Distance patterns and a criterion for checking a proposed distance formula. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph
namespace DPD

variable {V : Type*} {G : SimpleGraph V} {M : Finset V}

noncomputable def pattern (G : SimpleGraph V) (M : Finset V) (u : V) : Finset ℕ :=
  M.image (G.dist u)

theorem mem_pattern {u : V} {r : ℕ} :
    r ∈ pattern G M u ↔ ∃ v ∈ M, G.dist u v = r := Finset.mem_image

theorem zero_mem (hc : G.Connected) (u : V) :
    0 ∈ pattern G M u ↔ u ∈ M := by
  simp [mem_pattern, hc.dist_eq_zero_iff]

structure IsDPD (G : SimpleGraph V) (M : Finset V) : Prop where
  connected : G.Connected
  nonempty : M.Nonempty
  inj : Function.Injective (pattern G M)

def HasDPD (G : SimpleGraph V) : Prop := ∃ M, IsDPD G M

/-- The least size of a DPD-set, with value zero if there is none. -/
noncomputable def number (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ M, IsDPD G M ∧ M.card = n}

theorem IsDPD.upper (h : IsDPD G M) : number G ≤ M.card :=
  Nat.sInf_le (s := {n | ∃ M, IsDPD G M ∧ M.card = n}) ⟨M, h, rfl⟩

theorem HasDPD.attained (h : HasDPD G) : ∃ M, IsDPD G M ∧ M.card = number G := by
  obtain ⟨M, h⟩ := h
  exact Nat.sInf_mem (s := {n | ∃ M, IsDPD G M ∧ M.card = n}) ⟨M.card, M, h, rfl⟩

theorem number_eq (h : IsDPD G M) (hl : ∀ S, IsDPD G S → M.card ≤ S.card) :
    number G = M.card := by
  obtain ⟨S, hs, e⟩ := HasDPD.attained ⟨M, h⟩
  exact le_antisymm h.upper (e ▸ hl S hs)

theorem diam_eq [Finite V] (hc : G.Connected) {d : ℕ}
    (hu : ∀ u v, G.dist u v ≤ d) (hl : ∃ u v, G.dist u v = d) : G.diam = d := by
  let := hc.nonempty
  obtain ⟨u, v, h⟩ := G.exists_dist_eq_diam
  obtain ⟨x, y, e⟩ := hl
  exact le_antisymm (h ▸ hu u v) (e ▸
    (dist_le_diam (u := x) (v := y) (connected_iff_ediam_ne_top.mp hc)))

/-- A potential vanishing at the target, changing by at most one per edge and
admitting a decreasing step elsewhere, computes graph distance. -/
theorem certify [Nonempty V] (G : SimpleGraph V) (d : V → V → ℕ)
    (hz : ∀ v, d v v = 0)
    (lip : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (step : ∀ u w, u ≠ w → ∃ v, G.Adj u v ∧ d v w < d u w) :
    G.Connected ∧ ∀ u w, G.dist u w = d u w := by
  have up (w u : V) : ∃ p : G.Walk u w, p.length ≤ d u w := by
    induction u using WellFounded.induction (measure (fun v => d v w)).wf with
    | h u ih =>
      by_cases e : u = w
      · subst u
        exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨v, a, lt⟩ := step u w e
      obtain ⟨p, hp⟩ := ih v lt
      exact ⟨.cons a p, by rw [Walk.length_cons]; omega⟩
  have hc : G.Connected := ⟨fun u w => ⟨(up w u).choose⟩⟩
  refine ⟨hc, fun u w => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := up w u
    exact (dist_le p).trans hp
  · have low {x y : V} (p : G.Walk x y) : d x y ≤ p.length := by
      induction p with
      | nil => simp [hz]
      | cons a p ih => exact (lip _ _ _ a).trans (Nat.add_le_add_right ih 1)
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u w
    exact hp ▸ low p

#print axioms mem_pattern
#print axioms zero_mem
#print axioms IsDPD.upper
#print axioms HasDPD.attained
#print axioms number_eq
#print axioms diam_eq
#print axioms certify
end DPD
