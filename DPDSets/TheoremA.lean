module

public import DPDSets.Blocks
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph
namespace DPD.Regular

variable {b m : ℕ}

def marked (t : Layer b) (z : Fin m) : Prop :=
  t.val = 0 ∨ z.val.testBit (t.val - 1) = true

noncomputable def markers (b m : ℕ) : Finset (Fin (len b) × Fin m) := by
  classical
  exact Finset.univ.filter fun v => ∃ c t, v.1 = pos (b := b) c t ∧ marked t v.2

theorem mem_markers {a : Fin (len b)} {z : Fin m} :
    (a,z) ∈ markers b m ↔ ∃ c t, a = pos c t ∧ marked t z := by
  classical
  simp [markers]

noncomputable abbrev profile (b m : ℕ) := pattern (product (len b) m) (markers b m)

def Close (x y : Fin (len b)) (c d : Fin 4) (t u : Layer b) : Prop :=
  arc x (pos c t) ≤ arc y (pos d u) + 1 ∧ arc y (pos d u) ≤ arc x (pos c t) + 1

variable {x y : Fin (len b)} {h k : Fin m}

/-- Follow the value obtained using the observer's own label. -/
theorem hit (eq : profile b m (x,h) = profile b m (y,k)) (c : Fin 4)
    (t : Layer b) (ht : marked t h) :
    ∃ d u, Close x y c d t u ∧ arc y (pos d u) ≤ arc x (pos c t) ∧
      (arc x (pos c t) = arc y (pos d u) → marked u k) := by
  have hn : 3 ≤ len b := by unfold len width; omega
  have hp : arc x (pos c t) ∈ profile b m (x,h) := by
    apply mem_pattern.mpr
    exact ⟨(pos c t,h), mem_markers.mpr ⟨c,t,rfl,ht⟩, by simp [product_dist hn]⟩
  rw [eq] at hp
  obtain ⟨⟨a,z⟩, ha, hd⟩ := mem_pattern.mp hp
  obtain ⟨d,u,rfl,hu⟩ := mem_markers.mp ha
  rw [product_dist hn] at hd
  refine ⟨d,u, ?_⟩
  unfold Close
  split at hd
  · subst z
    exact ⟨by omega, by omega, fun _ => hu⟩
  · exact ⟨by omega, by omega, by omega⟩

/-- In an isolated block the matches at layer zero in both directions
force zero residual and equal cycle coordinates. -/
theorem align (eq : profile b m (x,h) = profile b m (y,k)) :
    x = y ∧ ∃ c, ∀ d t u,
      (Close x y c d t u → c = d ∧ t = u) ∧
      (Close x y d c u t → c = d ∧ t = u) := by
  have hz : tag (shift x y) = 0 := by
    apply cover _ (mirror x y)
    intro c
    obtain ⟨d,u,cl,_⟩ := hit eq c 0 (.inl rfl)
    exact ⟨d, (match_layer cl).imp_left And.left⟩
  obtain ⟨c,hc⟩ := isolated (mirror x y)
  have left (d t u) (cl : Close x y c d t u) : c = d ∧ Translates x y c d t u := by
    have tr := (match_layer cl).resolve_right (hc d).1
    exact ⟨same _ _ (tr.1.trans hz), tr⟩
  have right (d t u) (cl : Close x y d c u t) : c = d ∧ Translates x y d c u t := by
    have tr := (match_layer cl).resolve_right (hc d).2
    exact ⟨(same _ _ (tr.1.trans hz)).symm, tr⟩
  have hr : residual x y = 0 := by
    obtain ⟨d,u,cl,le,_⟩ := hit eq c 0 (.inl rfl)
    obtain ⟨f,t,cr,ge,_⟩ := hit eq.symm c 0 (.inl rfl)
    obtain ⟨rfl,_,a⟩ := left d 0 u cl
    obtain ⟨rfl,_,r⟩ := right f 0 t ⟨cr.2,cr.1⟩
    dsimp only [Fin.val_zero] at a r
    have eu : u = 0 := by apply Fin.ext; rw [Fin.val_zero]; omega
    have et : t = 0 := by apply Fin.ext; rw [Fin.val_zero]; omega
    subst u t
    have := a.2.2 (le_antisymm ge le)
    simp at this
    exact this
  refine ⟨recover hz hr, c, fun d t u => ⟨fun cl => ?_, fun cl => ?_⟩⟩
  · obtain ⟨e,_,a⟩ := left d t u cl
    dsimp only at a
    exact ⟨e, by apply Fin.ext; omega⟩
  · obtain ⟨e,_,a⟩ := right d t u cl
    dsimp only at a
    exact ⟨e, by apply Fin.ext; omega⟩

theorem distinguish (hb : m ≤ 2^b) :
    Function.Injective (profile b m) := by
  rintro ⟨x,h⟩ ⟨y,k⟩ eq
  obtain ⟨rfl,c,key⟩ := align eq
  have read (t : Layer b) : marked t h ↔ marked t k := by
    constructor
    · intro a
      obtain ⟨d,u,cl,_,f⟩ := hit eq c t a
      obtain ⟨rfl,rfl⟩ := (key d t u).1 cl
      exact f rfl
    · intro a
      obtain ⟨d,u,cl,_,f⟩ := hit eq.symm c t a
      obtain ⟨rfl,rfl⟩ := (key d t u).2 ⟨cl.2,cl.1⟩
      exact f rfl
  congr 1
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · have he := read ⟨i+1, by omega⟩
    apply Bool.eq_iff_iff.mpr
    simpa [marked] using he
  have hm : m ≤ 2^i := hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_eq_false_of_lt (h.isLt.trans_le hm),
      Nat.testBit_eq_false_of_lt (k.isLt.trans_le hm)]

theorem markers_dpd (hm : 2 ≤ m) (hb : m ≤ 2^b) :
    IsDPD (product (len b) m) (markers b m) := by
  refine ⟨connected (by unfold len width; omega) hm, ?_, distinguish hb⟩
  exact ⟨(pos (b := b) 0 0, ⟨0, by omega⟩), mem_markers.mpr ⟨0,0,rfl,.inl rfl⟩⟩

/-- The regular construction with precisely the length and markers of Theorem A. -/
theorem theoremA (k : ℕ) (hk : 3 ≤ k) :
    let b := Nat.clog 2 (k-1)
    let L := 13 * (6*b + 3)
    let G := product L (k-1)
    G.Connected ∧ G.IsRegularOfDegree k ∧ IsDPD G (markers b (k-1)) ∧
      Fintype.card (Fin L × Fin (k-1)) = 13 * (k-1) * (6*b+3) := by
  dsimp only
  have hm : 2 ≤ k-1 := by omega
  have dpd := markers_dpd hm (Nat.le_pow_clog (by decide : 1 < 2) (k-1))
  refine ⟨dpd.connected, ?_, dpd, ?_⟩
  · simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using
      regular (n := len (Nat.clog 2 (k-1))) (by unfold len width; omega) hm
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring

#print axioms mem_markers
#print axioms hit
#print axioms align
#print axioms distinguish
#print axioms markers_dpd
#print axioms theoremA
end DPD.Regular
