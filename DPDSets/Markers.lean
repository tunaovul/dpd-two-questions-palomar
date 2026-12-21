module

public import DPDSets.Spine

/-! Mark every positive even depth in columns 1 through L, except
that the deepest such marker in column 1 moves to column 0. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph
namespace DPD.Comb

open Spine
variable {h L : ℕ}

abbrev evenTop (h : ℕ) := 2 * (h/2)

/-- The mark indexed by a column and a positive even depth, both zero-based. -/
def entry (p : Fin L × Fin (h/2)) : Base h L :=
  (⟨if p.1.val = 0 ∧ p.2.val+1 = h/2 then 0 else p.1.val+1,
    by split <;> omega⟩, ⟨2*(p.2.val+1), by omega⟩)

def marks (h L : ℕ) : Finset (Base h L) :=
  Finset.univ.image (entry (h := h) (L := L))

theorem entry_inj : Function.Injective (entry (h := h) (L := L)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  simp only [entry, Prod.mk.injEq, Fin.mk.injEq] at eq
  exact Prod.ext (Fin.ext (by dsimp; split_ifs at eq <;> simp_all)) (Fin.ext (by dsimp; omega))

theorem count (h L : ℕ) : (marks h L).card = L * (h/2) := by
  simp [marks, Finset.card_image_of_injective _ entry_inj]

def Mark (h L k x : ℕ) : Prop :=
  k ≤ L ∧ 2 ≤ x ∧ x ≤ evenTop h ∧ x % 2 = 0 ∧
  (k = 0 → x = evenTop h) ∧ (k = 1 → x ≠ evenTop h)

theorem membership (hL : 6 ≤ L) (v : Base h L) :
    v ∈ marks h L ↔ Mark h L v.1.val v.2.val := by
  unfold marks Mark evenTop
  constructor
  · intro hv
    obtain ⟨⟨i,t⟩,_,rfl⟩ := Finset.mem_image.mp hv
    dsimp [entry]
    split <;> omega
  intro hv
  refine Finset.mem_image.mpr ⟨(⟨v.1.val-1, by omega⟩,⟨v.2.val/2-1, by omega⟩),
    Finset.mem_univ _, ?_⟩
  apply Prod.ext <;> apply Fin.ext <;> dsimp [entry]
  · split <;> omega
  · omega

theorem nonempty (hh : 4 ≤ h) (hL : 6 ≤ L) : (marks h L).Nonempty := by
  rw [← Finset.card_pos,count]
  exact Nat.mul_pos (by omega) (by omega)

theorem base_nontrivial (h : ℕ) (hL : 6 ≤ L) : Nontrivial (Base h L) := by
  refine ⟨(0,0), (Fin.last L,0), ?_⟩
  simp
  omega

abbrev Point (h L : ℕ) := Blow.Vertex (marks h L)
def graph (h L : ℕ) := Blow.graph (tree h L) (marks h L)
def M (h L : ℕ) := Blow.originals (marks h L)
noncomputable abbrev F (v : Point h L) := pattern (graph h L) (M h L) v

def col (v : Point h L) := (Blow.proj v).1.val
def depth (v : Point h L) := (Blow.proj v).2.val

theorem bounds (v : Point h L) : col v ≤ L ∧ depth v ≤ h :=
  ⟨Nat.le_of_lt_succ (Blow.proj v).1.isLt, Nat.le_of_lt_succ (Blow.proj v).2.isLt⟩

theorem connected (h : ℕ) (hL : 6 ≤ L) : (graph h L).Connected := by
  let := base_nontrivial h hL
  exact (Blow.certified (verified h L).1 _).1

theorem diam (hh : 4 ≤ h) (hL : 6 ≤ L) : (graph h L).diam = L + 2*h := by
  let := base_nontrivial h hL
  rw [graph, Blow.diameter (verified h L).1 (nonempty hh hL), diameter h (by omega)]
  omega

#print axioms entry_inj
#print axioms count
#print axioms membership
#print axioms nonempty
#print axioms base_nontrivial
#print axioms bounds
#print axioms connected
#print axioms diam
end DPD.Comb
