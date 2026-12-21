module

public import DPDSets.Profiles
public import Mathlib.Tactic.Ring

/-! The whole G(h,L) family, including unbounded excess over the diameter. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph
namespace DPD.Comb

variable {h L : ℕ} {v w : Point h L}

theorem top_eq (hh : 4 ≤ h) (hL : 6 ≤ L) (eq : F v = F w) : top v = top w :=
  le_antisymm (upper hh hL w (eq ▸ reaches_top hh hL v))
    (upper hh hL v (eq.symm ▸ reaches_top hh hL w))

/-- If the second depth is larger, the consecutive values at offsets 3
and 4 force it to be larger by exactly one. Its local value from depth 2
then violates parity at vertex v. -/
theorem depth_ge (hh : 4 ≤ h) (hL : 6 ≤ L) (eq : F v = F w) : depth w ≤ depth v := by
  by_contra! lt
  have p : depth v + 3 ∈ F w := eq ▸ nearby hh hL v 1 (by decide) (by decide)
  have q : depth v + 4 ∈ F w := eq ▸ nearby hh hL v 2 (by decide) (by decide)
  have par := low_parity hh hL w p (by omega)
  have step : depth w = depth v + 1 := by
    by_contra ne
    have := low_parity hh hL w q (by omega)
    omega
  have hc : 0 < col w := by
    have ht := top_eq hh hL eq
    have := bounds v
    unfold top at ht
    omega
  obtain ⟨r,hr,hr'⟩ := small hh hL w hc (by omega)
  have a := low_parity hh hL w hr (by omega)
  have b := low_parity hh hL v (r := r) (eq.symm ▸ hr) (by omega)
  omega

theorem decode (hh : 4 ≤ h) (hL : 6 ≤ L) (even : L % 2 = 0) (eq : F v = F w) :
    v = w := by
  have dx := le_antisymm (depth_ge hh hL eq.symm) (depth_ge hh hL eq)
  have ht := top_eq hh hL eq
  have side : 2 * col v ≤ L ↔ 2 * col w ≤ L := by
    rw [← below_top hh hL even v, ← below_top hh hL even w, ht, eq]
  have dc : col v = col w := by
    have := bounds v
    have := bounds w
    unfold top at ht
    omega
  let := base_nontrivial h hL
  apply Blow.eq_of_proj (Spine.verified h L).1 eq
  exact Prod.ext (Fin.ext dc) (Fin.ext dx)

theorem distinguishing (hh : 4 ≤ h) (hL : 6 ≤ L) (even : L % 2 = 0) :
    IsDPD (graph h L) (M h L) := by
  refine ⟨connected h hL, ?_, fun _ _ e => decode hh hL even e⟩
  obtain ⟨x,hx⟩ := nonempty hh hL
  exact ⟨Sum.inl x, Blow.mem_originals.mpr ⟨x,hx,rfl⟩⟩

/-- Theorem 6 from the note. -/
theorem family (hh : 4 ≤ h) (hL : 6 ≤ L) (even : L % 2 = 0) :
    IsDPD (graph h L) (M h L) ∧ (graph h L).diam = L + 2*h ∧
    number (graph h L) = L * (h/2) := by
  have d := distinguishing hh hL even
  exact ⟨d, diam hh hL, (Blow.optimal d).trans (count h L)⟩

/-- Taking L = 2h gives the quadratic lower bound d(d - 4)/16. -/
theorem quadratic (hh : 4 ≤ h) :
    let G := graph h (2*h)
    HasDPD G ∧ G.diam = 4*h ∧ G.diam * (G.diam - 4) ≤ 16 * number G := by
  obtain ⟨d,a,b⟩ := family hh (show 6 ≤ 2*h by omega) (by omega)
  have hd : (graph h (2*h)).diam = 4*h := by omega
  refine ⟨⟨_,d⟩,hd,?_⟩
  rw [hd,b]
  calc
    _ ≤ 4*h * (8*(h/2)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by
      ring

theorem ratio (n : ℕ) :
    ∃ h, 4 ≤ h ∧ HasDPD (graph h (2*h)) ∧
      n * (graph h (2*h)).diam < number (graph h (2*h)) := by
  let h := 4*n+4
  have hh : 4 ≤ h := by unfold h; omega
  obtain ⟨d,a,b⟩ := family hh (show 6 ≤ 2*h by omega) (by omega)
  refine ⟨h,hh,⟨_,d⟩,?_⟩
  rw [a,b, ← two_mul, Nat.mul_comm n, Nat.mul_assoc 2 (2*h), Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left (by unfold h; omega) (by omega)

theorem excess (n : ℕ) :
    ∃ L, 6 ≤ L ∧ L % 2 = 0 ∧ HasDPD (graph 4 L) ∧
      n < number (graph 4 L) - (graph 4 L).diam := by
  let L := 2*n+10
  have hl : 6 ≤ L := by unfold L; omega
  have he : L % 2 = 0 := by unfold L; omega
  obtain ⟨d,a,b⟩ := family (by decide : 4 ≤ 4) hl he
  refine ⟨L,hl,he,⟨_,d⟩,?_⟩
  rw [a,b]
  unfold L
  omega

/-- Theorem B, with finite connected witnesses for every requested excess. -/
theorem unbounded (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ HasDPD G ∧
      n < number G - G.diam := by
  obtain ⟨L,hl,_,hd,hg⟩ := excess n
  exact ⟨Point 4 L, inferInstance, graph 4 L, connected 4 hl, hd, hg⟩

#print axioms top_eq
#print axioms depth_ge
#print axioms decode
#print axioms distinguishing
#print axioms family
#print axioms quadratic
#print axioms ratio
#print axioms excess
#print axioms unbounded
end DPD.Comb
