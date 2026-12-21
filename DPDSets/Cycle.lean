module

public import DPDSets.DPD
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph
namespace DPD.Regular
variable {n m : ℕ}

def arc (x a : Fin n) : ℕ :=
  let d := (x.val - a.val) + (a.val - x.val)
  min d (n - d)

theorem edge (hn : 3 ≤ n) (x y : Fin n) :
    (cycleGraph n).Adj x y ↔
    x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    (x.val = 0 ∧ y.val + 1 = n) ∨ (y.val = 0 ∧ x.val + 1 = n) := by
  rw [cycleGraph_adj']
  have h := Fin.intCast_val_sub_eq_sub_add_ite x y
  have g := Fin.intCast_val_sub_eq_sub_add_ite y x
  split at h <;> split at g <;> omega

set_option maxHeartbeats 800000 in
theorem cycle_dist (hn : 3 ≤ n) (x a : Fin n) :
    (cycleGraph n).dist x a = arc x a := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine (certify (cycleGraph n) arc ?_ ?_ ?_).2 x a
  · simp [arc]
  · intro u v w huv
    rw [edge hn] at huv
    simp only [arc]
    omega
  intro u w ne
  by_cases h : u.val < w.val
  · by_cases near : 2 * (w.val - u.val) ≤ n
    · refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
      constructor <;> simp only [edge hn, arc, true_or]; omega
    by_cases z : u.val = 0
    · refine ⟨⟨n-1, by omega⟩, ?_⟩
      constructor <;> simp only [edge hn, arc] <;> omega
    refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
    constructor <;> simp only [edge hn, arc] <;> omega
  by_cases near : 2 * (u.val - w.val) ≤ n
  · refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
    constructor <;> simp only [edge hn, arc] <;> omega
  by_cases z : u.val + 1 = n
  · refine ⟨⟨0, by omega⟩, ?_⟩
    constructor <;> simp only [edge hn, arc, true_and] <;> omega
  refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
  constructor <;> simp only [edge hn, arc, true_or]; omega

abbrev product (n m : ℕ) := cycleGraph n □ (⊤ : SimpleGraph (Fin m))

theorem connected (hn : 3 ≤ n) (hm : 2 ≤ m) : (product n m).Connected := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact Connected.boxProd ⟨preconnected_cycleGraph⟩ connected_top

theorem regular (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (product n m).IsRegularOfDegree (m + 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 3 := ⟨n - 3, by omega⟩
  intro v
  rw [degree_boxProd, cycleGraph_degree_three_le, IsRegularOfDegree.top.degree_eq,
    Fintype.card_fin]
  omega

theorem product_dist (hn : 3 ≤ n) (x a : Fin n) (h z : Fin m) :
    (product n m).dist (x,h) (a,z) = arc x a + if h = z then 0 else 1 := by
  have he := (preconnected_cycleGraph x a).coe_dist_eq_edist
  rw [cycle_dist hn] at he
  unfold product dist
  rw [edist_boxProd]
  simp only [← he, edist_top]
  split <;> simp

#print axioms edge
#print axioms cycle_dist
#print axioms connected
#print axioms regular
#print axioms product_dist
end DPD.Regular
