module

public import DPDSets.Markers

/-! Profile information for G(h,L). We only need a few external values,
the top two positions and the parity of local values. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph Sum
namespace DPD.Comb
open Spine
variable {h L : ℕ}

theorem value (hL : 6 ≤ L) (v : Point h L) (u : Base h L) :
    (graph h L).dist v (inl u) = length (Blow.proj v) u ∨
    (Blow.proj v = u ∧ (graph h L).dist v (inl u) = 2) := by
  let := base_nontrivial h hL
  by_cases e : Blow.proj v = u
  · by_cases eq : v = inl u
    · left
      rw [eq, dist_self]
      change 0 = length u u
      simp [length,delta]
    right
    refine ⟨e, ?_⟩
    rw [graph, (Blow.certified (verified h L).1 _).2, Blow.metric,
      ite_eq_left (show Blow.proj v = Blow.proj (M := marks h L) (inl u) from e), ite_eq_right eq]
  left
  exact (Blow.apart (verified h L).1 (a := v) (b := inl u) e).trans ((verified h L).2 _ _)

theorem reach (hL : 6 ≤ L) (v : Point h L) {j y r : ℕ}
    (hm : Mark h L j y) (ne : col v ≠ j)
    (e : depth v + delta (col v) j + y = r) : r ∈ F v := by
  let u : Base h L := (⟨j, Nat.lt_succ_of_le hm.1⟩, ⟨y, by
    have := hm.2.2.1
    unfold evenTop at this
    omega⟩)
  have hu : u ∈ marks h L := (membership hL u).mpr hm
  refine mem_pattern.mpr ⟨inl u, Blow.mem_originals.mpr ⟨_,hu,rfl⟩, ?_⟩
  rcases value hL v u with a | ⟨a,_⟩
  · rw [a, length, ite_eq_right (show (Blow.proj v).1.val ≠ u.1.val from ne)]
    exact e
  exact (ne (congrArg (fun p : Base h L => p.1.val) a)).elim

theorem local_or_external (hh : 4 ≤ h) (hL : 6 ≤ L) (v : Point h L)
    {r : ℕ} (hr : r ∈ F v) :
    (r ≤ h ∧ r % 2 = depth v % 2) ∨
      ∃ j y, Mark h L j y ∧ col v ≠ j ∧ r = depth v + delta (col v) j + y := by
  obtain ⟨w,hw,rfl⟩ := mem_pattern.mp hr
  obtain ⟨u,hu,rfl⟩ := Blow.mem_originals.mp hw
  have hm := (membership hL u).mp hu
  have hy := hm.2.2.2.1
  unfold depth col
  rcases value hL v u with e | ⟨e,d⟩
  · rw [e,length]
    split
    · left
      unfold delta
      omega
    · exact Or.inr ⟨_,_,hm,by assumption,rfl⟩
  left
  rw [e,d]
  omega

theorem low_parity (hh : 4 ≤ h) (hL : 6 ≤ L) (v : Point h L)
    {r : ℕ} (hr : r ∈ F v) (lt : r < depth v + 3) : r % 2 = depth v % 2 := by
  rcases local_or_external hh hL v hr with a | ⟨j,y,hm,ne,e⟩
  · exact a.2
  have := hm.2.1
  unfold delta at e
  omega

theorem small (hh : 4 ≤ h) (hL : 6 ≤ L) (v : Point h L)
    (hc : 0 < col v) (hx : 0 < depth v) : ∃ r ∈ F v, r < depth v + 2 := by
  let u : Base h L := ((Blow.proj v).1,⟨2, by omega⟩)
  have hu : u ∈ marks h L := by
    apply (membership hL u).mpr
    change Mark h L (col v) 2
    have := bounds v
    unfold Mark evenTop
    omega
  refine ⟨_, mem_pattern.mpr ⟨inl u, Blow.mem_originals.mpr ⟨_,hu,rfl⟩, rfl⟩, ?_⟩
  rcases value hL v u with e | ⟨_,d⟩
  · rw [e, length, ite_eq_left rfl]
    change delta (depth v) 2 < depth v + 2
    unfold delta
    omega
  omega

/-- An offset of one or two columns, into a column marked at depth two. -/
theorem nearby (hh : 4 ≤ h) (hL : 6 ≤ L) (v : Point h L) (r : ℕ)
    (hr : 1 ≤ r) (hr' : r ≤ 2) : depth v + (r+2) ∈ F v := by
  have hk := bounds v
  by_cases hc : col v + r ≤ L
  · apply reach hL v (j := col v + r) (y := 2)
    · unfold Mark evenTop; omega
    · omega
    · unfold delta; omega
  apply reach hL v (j := col v - r) (y := 2)
  · unfold Mark evenTop; omega
  · omega
  · unfold delta; omega

def top (v : Point h L) :=
  depth v + max (col v) (L - col v) + evenTop h

theorem reaches_top (hh : 4 ≤ h) (hL : 6 ≤ L) (v : Point h L) : top v ∈ F v := by
  have hk := bounds v
  by_cases hc : 2*col v ≤ L
  · apply reach hL v (j := L) (y := evenTop h)
    · unfold Mark evenTop; omega
    · omega
    · unfold top delta; omega
  apply reach hL v (j := 0) (y := evenTop h)
  · unfold Mark evenTop; omega
  · omega
  · unfold top delta; omega

theorem upper (hh : 4 ≤ h) (hL : 6 ≤ L) (v : Point h L)
    {r : ℕ} (hr : r ∈ F v) : r ≤ top v := by
  have hk := bounds v
  unfold top evenTop
  rcases local_or_external hh hL v hr with a | ⟨j,y,hm,ne,e⟩
  · omega
  unfold Mark evenTop at hm
  unfold delta at e
  omega

/-- On the right half the deepest marker at column 0 supplies the top.
The one missing at column 1 leaves a gap just below it. -/
theorem below_top (hh : 4 ≤ h) (hL : 6 ≤ L) (even : L % 2 = 0) (v : Point h L) :
    top v - 1 ∈ F v ↔ 2*col v ≤ L := by
  have hk := bounds v
  constructor
  · intro hr
    by_contra! hc
    rcases local_or_external hh hL v hr with a | ⟨j,y,hm,ne,e⟩
    · unfold top evenTop at a
      omega
    unfold Mark evenTop at hm
    unfold top evenTop delta at e
    omega
  intro hc
  apply reach hL v (j := L-1) (y := evenTop h)
  · unfold Mark evenTop; omega
  · omega
  · unfold top delta; omega

#print axioms value
#print axioms reach
#print axioms local_or_external
#print axioms low_parity
#print axioms small
#print axioms nearby
#print axioms reaches_top
#print axioms upper
#print axioms below_top
end DPD.Comb
