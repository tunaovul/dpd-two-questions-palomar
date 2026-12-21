module

public import DPDSets.DPD
public import Mathlib.Data.Finset.Powerset

/-! The graph of Section 3.1. The distance table and exhaustive subset test
are verified by reduction in the kernel. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph
namespace DPD.Seven

abbrev V := Fin 7

def edges : List (V × V) := [(0,1),(1,2),(1,5),(1,6),(2,3),(3,4),(4,5),(4,6)]

def graph : SimpleGraph V where
  Adj x y := (x,y) ∈ edges ∨ (y,x) ∈ edges
  symm.symm _ _ := Or.symm
  loopless.irrefl := by decide

instance : DecidableRel graph.Adj := fun x y =>
  inferInstanceAs (Decidable ((x,y) ∈ edges ∨ (y,x) ∈ edges))

def table (x y : V) : ℕ :=
  let rows : List (List ℕ) :=
    [[0,1,2,3,3,2,2],
     [1,0,1,2,2,1,1],
     [2,1,0,1,2,2,2],
     [3,2,1,0,1,2,2],
     [3,2,2,1,0,1,1],
     [2,1,2,2,1,0,2],
     [2,1,2,2,1,2,0]]
  rows[x.val]![y.val]!

theorem verified : graph.Connected ∧ ∀ x y, graph.dist x y = table x y :=
  certify graph table (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem diameter : graph.diam = 3 := by
  apply DPD.diam_eq verified.1
  · simp_rw [verified.2]
    decide +kernel
  · exact ⟨0,3,(verified.2 0 3).trans (by decide)⟩

def M : Finset V := {0,2,3,5}

theorem profile (S : Finset V) (x : V) :
    pattern graph S x = S.image (table x) := by
  rw [pattern, funext (verified.2 x)]

theorem witness : IsDPD graph M := by
  refine ⟨verified.1, ⟨0, by decide⟩, ?_⟩
  change ∀ ⦃x y⦄, pattern graph M x = pattern graph M y → x = y
  simp_rw [profile]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem collisions : ∀ S ∈ (Finset.univ : Finset V).powerset, S.card ≤ 3 →
    ∃ x y, x ≠ y ∧ S.image (table x) = S.image (table y) := by decide +kernel

theorem no_small (S : Finset V) (hs : S.card ≤ 3) : ¬IsDPD graph S := by
  obtain ⟨x,y,ne,e⟩ := collisions S (Finset.mem_powerset.mpr (Finset.subset_univ S)) hs
  intro h
  exact ne (h.inj (by rw [profile, profile, e]))

theorem result : Fintype.card V = 7 ∧ graph.diam = 3 ∧ IsDPD graph M ∧
    M.card = 4 ∧ number graph = 4 := by
  have hm : M.card = 4 := by decide
  refine ⟨rfl, diameter, witness, hm, (number_eq witness ?_).trans hm⟩
  intro S h
  by_contra! lt
  exact no_small S (by omega) h

#print axioms verified
#print axioms diameter
#print axioms profile
#print axioms witness
#print axioms collisions
#print axioms no_small
#print axioms result
end DPD.Seven
