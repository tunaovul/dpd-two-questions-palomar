module

public import DPDSets.Cycle
public import Mathlib.Tactic.Ring

/-! The fixed 13-residue calculation and the arithmetic of any matching layers. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace DPD.Regular

def code (c : Fin 4) : ℕ := if c = 0 then 0 else if c = 1 then 1 else if c = 2 then 4 else 6

def tag (s : ℤ) : Fin 13 := ⟨(s % 13).toNat, by omega⟩
def diff (c d : Fin 4) := tag ((code c : ℤ) - code d)
def sum (c d : Fin 4) := tag ((code c : ℤ) + code d)

-- A nonzero translation and one reflection cannot cover all four blocks.
set_option maxHeartbeats 2000000 in
theorem cover : ∀ δ σ : Fin 13,
    (∀ c, ∃ d, diff c d = δ ∨ sum c d = σ) → δ = 0 := by decide +kernel

theorem isolated : ∀ σ : Fin 13, ∃ c, ∀ d, sum c d ≠ σ ∧ sum d c ≠ σ := by
  decide +kernel

theorem same : ∀ c d, diff c d = 0 → c = d := by decide

abbrev width (b : ℕ) := 6*b+3
abbrev len (b : ℕ) := 13 * width b
abbrev Layer (b : ℕ) := Fin (b+1)
variable {b : ℕ}

def pos (c : Fin 4) (t : Layer b) : Fin (len b) :=
  ⟨code c * width b + 3*t.val, by
    have hc : ∀ i, code i ≤ 6 := by decide
    have := Nat.mul_le_mul_right (width b) (hc c)
    unfold len width at *
    omega⟩

-- Quotients giving the centres of the translation and reflection intervals.
def shift (x y : Fin (len b)) : ℤ :=
  ((x.val : ℤ) - y.val + 3*b + 1) / width b

def mirror (x y : Fin (len b)) : Fin 13 :=
  tag (((x.val : ℤ) + y.val + 1) / width b)

def residual (x y : Fin (len b)) : ℤ :=
  (x.val : ℤ) - y.val - shift x y * width b

theorem lift_arc {n : ℕ} (x a : Fin n) :
    ∃ i : ℤ, (x.val : ℤ) - a.val - i*n = arc x a ∨
      (x.val : ℤ) - a.val - i*n = -(arc x a : ℤ) := by
  by_cases h : 2 * (x.val - a.val) > n
  · refine ⟨1, Or.inr ?_⟩
    simp only [one_mul, arc]
    omega
  by_cases g : 2 * (a.val - x.val) > n
  · refine ⟨-1, Or.inl ?_⟩
    simp only [neg_one_mul, arc]
    omega
  refine ⟨0, ?_⟩
  simp only [zero_mul, arc]
  omega

theorem lift_layer (x : Fin (len b)) (c : Fin 4) (t : Layer b) :
    ∃ i : ℤ, tag i = tag (code c) ∧
      let p := (x.val : ℤ) - i * width b - 3*t.val
      p = arc x (pos c t) ∨ p = -(arc x (pos c t) : ℤ) := by
  obtain ⟨j, hj⟩ := lift_arc x (pos c t)
  refine ⟨code c + 13*j, Fin.ext ?_, ?_⟩
  · simp only [tag]
    omega
  have e : (x.val : ℤ) - ((code c : ℤ) + 13*j) * width b - 3*t.val =
      (x.val : ℤ) - (pos c t).val - j * len b := by
    simp only [pos, len, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  dsimp only
  rwa [e]

theorem translation {x y : Fin (len b)} {i j : ℤ} {t u : Layer b}
    {p q : ℤ} (hp : p = (x.val : ℤ) - i * width b - 3*t.val)
    (hq : q = (y.val : ℤ) - j * width b - 3*u.val)
    (h : -1 ≤ p-q ∧ p-q ≤ 1) :
    shift x y = i-j ∧ residual x y = 3*((t.val : ℤ) - u.val) + (p-q) := by
  have e : shift x y = i-j := by
    apply (Int.ediv_eq_iff_of_pos (show 0 < (width b : ℤ) by unfold width; omega)).2
    rw [sub_mul]
    unfold width at *
    omega
  refine ⟨e, ?_⟩
  rw [residual, e, sub_mul]
  omega

theorem reflection {x y : Fin (len b)} {i j : ℤ} {t u : Layer b}
    {p q : ℤ} (hp : p = (x.val : ℤ) - i * width b - 3*t.val)
    (hq : q = (y.val : ℤ) - j * width b - 3*u.val)
    (h : -1 ≤ p+q ∧ p+q ≤ 1) :
    mirror x y = tag (i+j) := by
  unfold mirror
  congr 1
  apply (Int.ediv_eq_iff_of_pos (show 0 < (width b : ℤ) by unfold width; omega)).2
  rw [add_mul]
  unfold width at *
  omega

def Translates (x y : Fin (len b)) (c d : Fin 4) (t u : Layer b) : Prop :=
  diff c d = tag (shift x y) ∧
  (let e := residual x y - 3*((t.val : ℤ)-u.val);
   -1 ≤ e ∧ e ≤ 1 ∧ (arc x (pos c t) = arc y (pos d u) → e = 0))

theorem match_layer {x y : Fin (len b)} {c d : Fin 4} {t u : Layer b}
    (h : arc x (pos c t) ≤ arc y (pos d u) + 1 ∧
      arc y (pos d u) ≤ arc x (pos c t) + 1) :
    Translates x y c d t u ∨ sum c d = mirror x y := by
  obtain ⟨i, hi, hp⟩ := lift_layer x c t
  obtain ⟨j, hj, hq⟩ := lift_layer y d u
  let p := (x.val : ℤ) - i * width b - 3*t.val
  let q := (y.val : ℤ) - j * width b - 3*u.val
  change p = _ ∨ p = _ at hp
  change q = _ ∨ q = _ at hq
  have ei := congrArg Fin.val hi
  have ej := congrArg Fin.val hj
  simp only [tag] at ei ej
  by_cases a : -1 ≤ p-q ∧ p-q ≤ 1
  · obtain ⟨s,r⟩ := translation (x := x) (y := y) (i := i) (j := j) (t := t) (u := u)
      (p := p) (q := q) rfl rfl a
    left
    refine ⟨?_, ?_⟩
    · rw [s]
      apply Fin.ext
      simp only [diff, tag]
      omega
    dsimp only
    omega
  right
  rw [reflection (x := x) (y := y) (i := i) (j := j) (t := t) (u := u)
    (p := p) (q := q) rfl rfl (by omega)]
  apply Fin.ext
  simp only [sum, tag]
  omega

theorem recover {x y : Fin (len b)} (hz : tag (shift x y) = 0)
    (hr : residual x y = 0) : x = y := by
  have h := congrArg Fin.val hz
  change ((shift x y % 13).toNat) = 0 at h
  unfold residual at hr
  have hx := x.isLt
  have hy := y.isLt
  unfold len at hx hy
  have hw : 0 ≤ (width b : ℤ) := by omega
  rcases lt_trichotomy (shift x y) 0 with hlt | he | hgt
  · have := Int.mul_le_mul_of_nonneg_right (show shift x y ≤ -13 by omega) hw
    omega
  · rw [he, zero_mul] at hr
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show 13 ≤ shift x y by omega) hw
    omega

#print axioms cover
#print axioms isolated
#print axioms same
#print axioms lift_arc
#print axioms lift_layer
#print axioms translation
#print axioms reflection
#print axioms match_layer
#print axioms recover
end DPD.Regular
