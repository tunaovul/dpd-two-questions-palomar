module

public import DPDSets.DPD

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph
namespace DPD

variable {V : Type*} {G : SimpleGraph V} {M : Finset V} {u v w : V}

/-- Taking one step along a shortest walk strictly decreases the distance. -/
theorem downhill (hc : G.Connected) (ne : u ≠ w) :
    ∃ a, G.Adj u a ∧ G.dist a w < G.dist u w := by
  obtain ⟨p,e⟩ := hc.exists_walk_length_eq_dist u w
  cases p with
  | nil => exact (ne rfl).elim
  | cons a p =>
    rw [Walk.length_cons] at e
    exact ⟨_, a, by have := dist_le p; omega⟩

def Twins (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∀ a, a ≠ u → a ≠ v → (G.Adj u a ↔ G.Adj v a)

theorem Twins.symm (h : Twins G u v) : Twins G v u :=
  ⟨h.1.symm, fun a av au => (h.2 a au av).symm⟩

theorem Twins.dist_le (h : Twins G u v) (hc : G.Connected) (ne : w ≠ u) :
    G.dist v w ≤ G.dist u w := by
  obtain ⟨a,ha,lt⟩ := downhill hc ne.symm
  by_cases e : a = v
  · subst a
    exact lt.le
  have had := dist_eq_one_iff_adj.mpr ((h.2 a ha.ne.symm e).mp ha)
  exact hc.dist_triangle (v := a) |>.trans (by omega)

theorem Twins.subset (h : Twins G u v) (hc : G.Connected) (both : u ∈ M ↔ v ∈ M) :
    pattern G M u ⊆ pattern G M v := by
  intro r hr
  obtain ⟨w,hw,rfl⟩ := mem_pattern.mp hr
  apply mem_pattern.mpr
  by_cases e : w = u
  · subst w
    exact ⟨v,both.mp hw,by simp⟩
  by_cases f : w = v
  · subst w
    exact ⟨u, both.mpr hw, dist_comm⟩
  exact ⟨w,hw,le_antisymm (h.dist_le hc e) (h.symm.dist_le hc f)⟩

theorem Twins.exactly_one (h : Twins G u v) (hm : IsDPD G M) :
    (u ∈ M ∧ v ∉ M) ∨ (v ∈ M ∧ u ∉ M) := by
  classical
  have ne : ¬(u ∈ M ↔ v ∈ M) := fun e => h.1 (hm.inj
    (Finset.Subset.antisymm (h.subset hm.connected e) (h.symm.subset hm.connected e.symm)))
  tauto

theorem twins_bound {I : Type*} [Fintype I] (hg : HasDPD G)
    (a b : I → V) (ht : ∀ i, Twins G (a i) (b i))
    (disj : ∀ i j w, (w = a i ∨ w = b i) → (w = a j ∨ w = b j) → i = j) :
    Fintype.card I ≤ number G := by
  obtain ⟨S,hs,es⟩ := hg.attained
  have pick (i : I) : ∃ w : S, w.val = a i ∨ w.val = b i := by
    rcases (ht i).exactly_one hs with h | h
    · exact ⟨⟨_,h.1⟩,.inl rfl⟩
    · exact ⟨⟨_,h.1⟩,.inr rfl⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j e
    exact disj i j (f i) (hf i) (e.symm ▸ hf j)
  rw [← es, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective f inj

#print axioms downhill
#print axioms Twins.symm
#print axioms Twins.dist_le
#print axioms Twins.subset
#print axioms Twins.exactly_one
#print axioms twins_bound
end DPD
