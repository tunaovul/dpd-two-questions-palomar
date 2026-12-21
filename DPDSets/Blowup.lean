module

public import DPDSets.Twins
public import Mathlib.Data.Fintype.Sum

/-! Double the vertices of a prescribed finset. The left summand consists
of originals, the right summand of their added copies. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph Sum
namespace DPD.Blow

variable {V : Type*} {G : SimpleGraph V} {M : Finset V}

abbrev Vertex (M : Finset V) := V ⊕ ↥M

def proj : Vertex M → V := Sum.elim id Subtype.val

def graph (G : SimpleGraph V) (M : Finset V) : SimpleGraph (Vertex M) :=
  G.comap proj

def originals (M : Finset V) : Finset (Vertex M) := M.map Function.Embedding.inl

theorem mem_originals {a : Vertex M} :
    a ∈ originals M ↔ ∃ z ∈ M, inl z = a := Finset.mem_map

theorem pair (G : SimpleGraph V) (m : M) :
    Twins (graph G M) (inl m.val) (inr m) ∧ ¬(graph G M).Adj (inl m.val) (inr m) :=
  ⟨⟨by simp, fun _ _ _ => Iff.rfl⟩, G.loopless.irrefl m.val⟩

theorem optimal (h : IsDPD (graph G M) (originals M)) : number (graph G M) = M.card := by
  have hlow := twins_bound (G := graph G M) ⟨_, h⟩
    (fun m : M => inl m.val) inr (fun m => (pair G m).1) (by
      intro i j w a b
      apply Subtype.ext
      rcases a with rfl | rfl <;> simpa using b)
  rw [Fintype.card_coe] at hlow
  exact le_antisymm (by simpa [originals] using h.upper) hlow

open scoped Classical in
noncomputable def metric (G : SimpleGraph V) (a b : Vertex M) :=
  if proj a = proj b then (if a = b then 0 else 2) else G.dist (proj a) (proj b)

variable [Nontrivial V]

theorem certified (hc : G.Connected) (M : Finset V) :
    (graph G M).Connected ∧ ∀ a b, (graph G M).dist a b = metric G a b := by
  classical
  apply certify
  · simp [metric]
  · intro a b w adj
    change G.Adj (proj a) (proj b) at adj
    by_cases ha : proj a = proj w
    · have hb : proj b ≠ proj w := by rw [← ha]; exact adj.ne.symm
      have d : G.dist (proj b) (proj w) = 1 := by
        rw [← ha]; exact dist_eq_one_iff_adj.mpr adj.symm
      simp only [metric, ite_eq_left ha, ite_eq_right hb, d]
      split <;> decide
    by_cases hb : proj b = proj w
    · have d : G.dist (proj a) (proj w) = 1 := by
        rw [← hb]; exact dist_eq_one_iff_adj.mpr adj
      simp only [metric, ite_eq_right ha, ite_eq_left hb, d]
      split <;> decide
    simp only [metric, ite_eq_right ha, ite_eq_right hb]
    have := hc.dist_triangle (u := proj a) (v := proj b) (w := proj w)
    rw [dist_eq_one_iff_adj.mpr adj] at this
    omega
  intro a w ne
  by_cases ha : proj a = proj w
  · obtain ⟨v,hv⟩ := hc.preconnected.exists_adj_of_nontrivial (proj a)
    refine ⟨inl v, hv, ?_⟩
    have d : G.dist v (proj w) = 1 := by
      rw [← ha]; exact dist_eq_one_iff_adj.mpr hv.symm
    have nv : proj (M := M) (inl v) ≠ proj w := ha ▸ hv.ne.symm
    rw [metric, ite_eq_right nv, metric, ite_eq_left ha, ite_eq_right ne]
    exact d ▸ (show 1 < 2 by decide)
  obtain ⟨v,hv,lt⟩ := downhill hc ha
  by_cases e : v = proj w
  · subst v
    exact ⟨w,hv,by simp [metric,ha,hc.pos_dist_of_ne ha]⟩
  refine ⟨inl v,hv,?_⟩
  rw [metric, ite_eq_right (show proj (M := M) (inl v) ≠ proj w from e), metric, ite_eq_right ha]
  exact lt

theorem apart (hc : G.Connected) {a b : Vertex M} (ne : proj a ≠ proj b) :
    (graph G M).dist a b = G.dist (proj a) (proj b) := by
  rw [(certified hc M).2, metric, ite_eq_right ne]

theorem double (hc : G.Connected) (m : M) :
    (graph G M).dist (inl m.val) (inr m) = 2 := by
  rw [(certified hc M).2]
  simp [metric, proj]

theorem old_dist (hc : G.Connected) (M : Finset V) (x y : V) :
    (graph G M).dist (inl x) (inl y) = G.dist x y := by
  by_cases e : x = y
  · subst y; simp
  exact apart hc e

theorem diameter [Finite V] (hc : G.Connected) (hm : M.Nonempty) :
    (graph G M).diam = max 2 G.diam := by
  classical
  let := Fintype.ofFinite V
  apply DPD.diam_eq (certified hc M).1
  · intro a b
    rw [(certified hc M).2,metric]
    have : G.dist (proj a) (proj b) ≤ G.diam :=
      dist_le_diam (connected_iff_ediam_ne_top.mp hc)
    split_ifs <;> omega
  · rcases le_total G.diam 2 with h | h
    · obtain ⟨x,hx⟩ := hm
      exact ⟨inl x, inr ⟨x,hx⟩, (double hc ⟨x,hx⟩).trans (max_eq_left h).symm⟩
    obtain ⟨x,y,e⟩ := G.exists_dist_eq_diam
    exact ⟨inl x,inl y, by rw [old_dist hc, e, max_eq_right h]⟩

theorem old_pattern (hc : G.Connected) (M : Finset V) (v : V) :
    pattern (graph G M) (originals M) (inl v) = pattern G M v := by
  ext r
  simp [mem_pattern, mem_originals, old_dist hc]

theorem copy_pattern (hc : G.Connected) (m : M) :
    pattern (graph G M) (originals M) (inr m) = insert 2 ((pattern G M m.val).erase 0) := by
  ext r
  rw [mem_pattern, Finset.mem_insert, Finset.mem_erase, mem_pattern]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨v,hv,rfl⟩ := mem_originals.mp hw
    by_cases e : m.val = v
    · subst v
      left
      rw [dist_comm, double hc]
    rw [apart hc (show proj (M := M) (inr m) ≠ proj (inl v) from e)]
    exact Or.inr ⟨(hc.pos_dist_of_ne e).ne',v,hv,rfl⟩
  · rintro (rfl | ⟨ne,v,hv,rfl⟩)
    · exact ⟨inl m.val, mem_originals.mpr ⟨_,m.property,rfl⟩, by rw [dist_comm,double hc]⟩
    exact ⟨inl v, mem_originals.mpr ⟨v,hv,rfl⟩,
      apart hc (show proj (M := M) (inr m) ≠ proj (inl v) from
        mt hc.dist_eq_zero_iff.mpr ne)⟩

/-- After decoding the projection, zero in the pattern distinguishes a copy. -/
theorem eq_of_proj (hc : G.Connected) {a b : Vertex M}
    (h : pattern (graph G M) (originals M) a = pattern (graph G M) (originals M) b)
    (e : proj a = proj b) : a = b := by
  have ha : a ∈ originals M ↔ b ∈ originals M := by
    rw [← zero_mem (certified hc M).1, h, zero_mem (certified hc M).1]
  cases a <;> cases b <;> simp [proj] at e
  · exact congrArg inl e
  · subst_vars
    simp [mem_originals] at ha
  · subst_vars
    simp [mem_originals] at ha
  · exact congrArg inr e

#print axioms mem_originals
#print axioms pair
#print axioms optimal
#print axioms certified
#print axioms apart
#print axioms double
#print axioms old_dist
#print axioms diameter
#print axioms old_pattern
#print axioms copy_pattern
#print axioms eq_of_proj
end DPD.Blow
