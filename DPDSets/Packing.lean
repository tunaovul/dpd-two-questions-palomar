module

public import DPDSets.DPD
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin

/-! The order lower bound accompanying the regular construction. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph Finset
namespace DPD

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

theorem level (hc : G.Connected) {x y : V} {i : ℕ} (hi : i ≤ G.dist x y) :
    ∃ z, G.dist x z = i := by
  have aux {v w : V} (p : G.Walk v w) (a : i ≤ G.dist x v) (b : G.dist x w ≤ i) :
      ∃ z, G.dist x z = i := by
    induction p with
    | nil => exact ⟨_, le_antisymm b a⟩
    | @cons v u w adj p ih =>
      by_cases h : G.dist x v = i
      · exact ⟨v,h⟩
      have := adj.diff_dist_adj (u := x)
      exact ih (by omega) b
  exact aux (hc y x).some hi (by simp)

variable [Fintype V] [DecidableRel G.Adj]

theorem packing (hc : G.Connected) (reg : G.IsRegularOfDegree k) :
    (G.diam / 3 + 1) * (k+1) ≤ Fintype.card V := by
  classical
  let := hc.nonempty
  obtain ⟨x,y,hxy⟩ := G.exists_dist_eq_diam
  let I := Fin (G.diam / 3 + 1)
  have levels (i : I) : ∃ z, G.dist x z = 3*i.val :=
    level hc (y := y) (by have hi := i.isLt; omega)
  choose z hz using levels
  let N (i : I) := insert (z i) (G.neighborFinset (z i))
  have cardN (i : I) : (N i).card = k+1 := by
    unfold N
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self _),
      card_neighborFinset_eq_degree, reg.degree_eq]
  let e (i : I) := (Finset.equivFinOfCardEq (cardN i)).symm
  let f (p : I × Fin (k+1)) : V := (e p.1 p.2).val
  have band (i : I) (v : V) (hv : v ∈ N i) :
      G.dist x v ≤ 3*i.val + 1 ∧ 3*i.val ≤ G.dist x v + 1 := by
    rw [← hz]
    rcases mem_insert.mp hv with rfl | a
    · omega
    have := ((G.mem_neighborFinset _ _).mp a).diff_dist_adj (u := x)
    omega
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    change (e i a).val = (e j b).val at eq
    have hi := band i _ (e i a).property
    have hj := band j _ (e j b).property
    rw [eq] at hi
    have : i = j := Fin.ext (by omega)
    subst j
    exact congrArg (Prod.mk i) ((e i).injective (Subtype.ext eq))
  simpa [I] using Fintype.card_le_of_injective f inj

omit [DecidableRel G.Adj] in
theorem patterns_bound {M : Finset V} (h : IsDPD G M) :
    Fintype.card V + 1 ≤ 2 ^ (G.diam + 1) := by
  classical
  let := h.connected.nonempty
  let S := univ.image (pattern G M)
  have ss : insert ∅ S ⊆ (range (G.diam+1)).powerset := by
    intro s hs
    apply mem_powerset.mpr
    rcases mem_insert.mp hs with rfl | hs
    · exact empty_subset _
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    intro n hn
    obtain ⟨y,_,rfl⟩ := mem_pattern.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (dist_le_diam
      (connected_iff_ediam_ne_top.mp h.connected)))
  have ne : ∅ ∉ S := by
    intro he
    obtain ⟨x,_,e⟩ := mem_image.mp he
    exact (h.nonempty.image (G.dist x)).ne_empty e
  have := card_le_card ss
  rw [card_insert_of_notMem ne, card_powerset, card_range] at this
  simpa only [S, card_image_of_injective _ h.inj, card_univ] using this

theorem order_lower_bound (h : HasDPD G) (reg : G.IsRegularOfDegree k) :
    (k+1) * Nat.clog 2 (k+2) ≤ 3 * Fintype.card V := by
  obtain ⟨M,h⟩ := h
  obtain ⟨v,_⟩ := h.nonempty
  have hk := G.degree_lt_card_verts v
  rw [reg.degree_eq] at hk
  have hs : Nat.clog 2 (k+2) ≤ G.diam+1 :=
    Nat.clog_le_of_le_pow (le_trans (by omega) (patterns_bound h))
  calc
    _ ≤ (k+1) * (3 * (G.diam / 3 + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * ((G.diam / 3 + 1) * (k+1)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (packing h.connected reg)

#print axioms level
#print axioms packing
#print axioms patterns_bound
#print axioms order_lower_bound
end DPD
