module

public import DPDSets.Blowup

/-! The common base graph of the two families, a spine with a pendant
path at every vertex. Coordinates are column and depth, starting at zero. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph
namespace DPD.Spine

abbrev Base (h L : ℕ) := Fin (L+1) × Fin (h+1)

def delta (x y : ℕ) := x-y + (y-x)

def Adjacent (i j : ℕ) := i+1 = j ∨ j+1 = i

def tree (h L : ℕ) : SimpleGraph (Base h L) where
  Adj v w := (v.1 = w.1 ∧ Adjacent v.2.val w.2.val) ∨
    (v.2.val = 0 ∧ w.2.val = 0 ∧ Adjacent v.1.val w.1.val)
  symm.symm := by
    intro v w
    unfold Adjacent
    omega
  loopless.irrefl := by
    intro v
    unfold Adjacent
    omega

variable {h L : ℕ}

def length (v w : Base h L) : ℕ :=
  if v.1.val = w.1.val then delta v.2.val w.2.val
  else v.2.val + delta v.1.val w.1.val + w.2.val

theorem lip (u v w : Base h L) (adj : (tree h L).Adj u v) :
    length u w ≤ length v w + 1 := by
  simp only [tree, Adjacent] at adj
  unfold length delta
  split_ifs <;> omega

theorem descend (u w : Base h L) (hne : u ≠ w) :
    ∃ v, (tree h L).Adj u v ∧ length v w < length u w := by
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := w
  simp only [ne_eq, Prod.mk.injEq] at hne
  by_cases e : i = j
  · subst j
    by_cases lt : x.val < y.val
    · refine ⟨(i,⟨x.val+1, by omega⟩), Or.inl ⟨rfl,Or.inl rfl⟩, ?_⟩
      simp only [length, ite_true, delta]
      omega
    refine ⟨(i,⟨x.val-1, by omega⟩), Or.inl ⟨rfl,Or.inr ?_⟩, ?_⟩
    · dsimp; omega
    simp only [length, ite_true, delta]
    omega
  by_cases z : x.val = 0
  · by_cases lt : i.val < j.val
    · refine ⟨(⟨i.val+1, by omega⟩,x), Or.inr ⟨z,z,Or.inl rfl⟩, ?_⟩
      simp only [length, delta]
      split_ifs <;> omega
    refine ⟨(⟨i.val-1, by omega⟩,x), Or.inr ⟨z,z,Or.inr ?_⟩, ?_⟩
    · dsimp; omega
    simp only [length, delta]
    split_ifs <;> omega
  refine ⟨(i,⟨x.val-1, by omega⟩), Or.inl ⟨rfl,Or.inr ?_⟩, ?_⟩
  · dsimp; omega
  simp only [length, delta]
  split_ifs <;> omega

theorem verified (h L : ℕ) : (tree h L).Connected ∧
    ∀ u v, (tree h L).dist u v = length u v :=
  certify _ _ (by simp [length,delta]) lip descend

theorem diameter (h : ℕ) (hL : 0 < L) : (tree h L).diam = L + 2*h := by
  apply DPD.diam_eq (verified h L).1
  · intro u v
    rw [(verified h L).2, length]
    unfold delta
    split <;> omega
  · refine ⟨(0,Fin.last h),(Fin.last L,Fin.last h), ?_⟩
    rw [(verified h L).2]
    rw [length, ite_eq_right (by simp; omega)]
    simp [delta]
    omega

#print axioms lip
#print axioms descend
#print axioms verified
#print axioms diameter
end DPD.Spine
