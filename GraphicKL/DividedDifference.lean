import GraphicKL.Localization

namespace GraphicKL.Localization

def Bound (x r : Rat) : Prop := -r ≤ x ∧ x ≤ r

instance (x r : Rat) : Decidable (Bound x r) := by
  unfold Bound
  infer_instance

theorem times_bound {x y a b : Rat} (hx : Bound x a) (hy : Bound y b) :
    Bound (x*y) (a*b) := by
  unfold Bound at *
  have ha : 0 ≤ a := by grind
  have lem (v : Rat) (hv : 0 ≤ v) (vb : v ≤ b) :
      -(a*b) ≤ x*v ∧ x*v ≤ a*b := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right hx.1 hv
    have h₂ := Rat.mul_le_mul_of_nonneg_right hx.2 hv
    have h₃ := Rat.mul_le_mul_of_nonneg_left vb ha
    grind
  by_cases hn : 0 ≤ y
  · exact lem y hn hy.2
  · have h := lem (-y) (by grind) (by grind)
    grind

namespace Rational

/-- Polynomial divided difference, computed without dividing by x-y.
    The returned pair is (P(y), P[x,y]). -/
def evaluateDifference (a : Nat → Rat) (x y : QComplex) :
    List Nat → QComplex × QComplex
  | [] => (⟨0,0⟩, ⟨0,0⟩)
  | i :: is =>
    let (v,d) := evaluateDifference a x y is
    let s := x.mul d
    ((y.mul v).addScalar (a i), ⟨s.re + v.re, s.im + v.im⟩)

def horner (a : Nat → Rat) (x : QComplex) (is : List Nat) : QComplex :=
  is.foldr (fun i acc => (x.mul acc).addScalar (a i)) ⟨0,0⟩

theorem value_part (a : Nat → Rat) (x y : QComplex) (is : List Nat) :
    (evaluateDifference a x y is).1 = horner a y is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (y.mul (evaluateDifference a x y is).1).addScalar (a i) =
      (y.mul (horner a y is)).addScalar (a i)
    rw [ih]

private theorem difference_identity (a : Nat → Rat) (x y : QComplex) (is : List Nat) :
    let v := horner a x is
    let w := horner a y is
    let d := (evaluateDifference a x y is).2
    v.re-w.re = (x.re-y.re)*d.re - (x.im-y.im)*d.im ∧
    v.im-w.im = (x.re-y.re)*d.im + (x.im-y.im)*d.re := by
  induction is with
  | nil =>
    simp [horner, evaluateDifference] <;> grind
  | cons i is ih =>
    dsimp only at ih ⊢
    simp only [horner, List.foldr_cons, evaluateDifference, QComplex.addScalar,
      QComplex.mul, value_part] at *
    grind

def slope (g : RootPolynomial) (x y : QComplex) : QComplex :=
  (evaluateDifference g.coeff x y (List.range g.length)).2

/-- Bounds on the value and polynomial divided difference on the rational
    square. These conditions are sufficient for the fixed-slope iteration.
    All four bounds concern only rational polynomial expressions. -/
structure ValueSlopeBounds (g : RootPolynomial) : Prop where
  centerRe : -(factor*radius/2) ≤ (g.eval center).re ∧
    (g.eval center).re ≤ factor*radius/2
  centerIm : -(factor*radius/2) ≤ (g.eval center).im ∧
    (g.eval center).im ≤ factor*radius/2
  slopeRe : ∀ x y, InBox x → InBox y →
    -(factor/4) ≤ (slope g x y).re ∧ (slope g x y).re ≤ factor/4
  slopeIm : ∀ x y, InBox x → InBox y →
    -(factor/4) ≤ (slope g x y).im + factor ∧ (slope g x y).im + factor ≤ factor/4

private theorem factor_pos : 0 < factor := by
  have two_pos : (0 : Rat) < 2 := by grind
  have precision_pos (n : Nat) : 0 < precision n := by
    have power_pos : (0 : Rat) < (2 : Rat)^n := Rat.pow_pos (n := n) two_pos
    have power_ne : (2 : Rat)^n ≠ 0 := by grind
    have product : precision n * (2 : Rat)^n = 1 :=
      Rat.div_mul_cancel (a := (1 : Rat)) power_ne
    apply Classical.byContradiction
    intro not_pos
    have nonpos : precision n ≤ 0 := by grind
    have scaled := Rat.mul_le_mul_of_nonneg_right nonpos (by grind : 0 ≤ (2 : Rat)^n)
    rw [product] at scaled
    grind
  have height_pos : 0 < height := by
    unfold height
    exact Rat.mul_pos (by grind) (precision_pos (100 + 1792))
  unfold factor
  exact Rat.mul_pos (Rat.mul_pos two_pos (Rat.pow_pos (n := 96768) two_pos)) height_pos

theorem box_of_valueSlope {g : RootPolynomial} (s : ValueSlopeBounds g) : BoxEstimates g := by
  have fp := factor_pos
  have fn : factor ≠ 0 := by grind
  have cancel (x : Rat) := Rat.div_mul_cancel (a := x) fn
  have cancel_le {x y : Rat} (h : x * factor ≤ y * factor) : x ≤ y := by
    apply Classical.byContradiction
    intro not_le
    have lt : y < x := by grind
    have scaled_lt := Rat.mul_lt_mul_of_pos_right lt fp
    grind
  have recover {x b : Rat} (h : Bound (x * factor) (b * factor)) : Bound x b := by
    rcases h with ⟨lo, hi⟩
    have lo' : (-b) * factor ≤ x * factor := by grind
    exact ⟨cancel_le lo', cancel_le hi⟩
  constructor
  · let p := g.eval center
    have h₁ : Bound (p.re/factor) (radius/2) := by
      apply recover
      rw [cancel]
      have h := s.centerRe
      change -(factor*radius/2) ≤ p.re ∧ p.re ≤ factor*radius/2 at h
      unfold Bound
      grind
    have h₂ : Bound (p.im/factor) (radius/2) := by
      apply recover
      rw [cancel]
      have h := s.centerIm
      change -(factor*radius/2) ≤ p.im ∧ p.im ≤ factor*radius/2 at h
      unfold Bound
      grind
    change Near (center.re+p.im/factor) center.re _ ∧ Near (center.im-p.re/factor) center.im _
    unfold Near Bound at *
    grind
  · intro x y hx hy r hr
    let d := slope g x y
    let p := g.eval x
    let q := g.eval y
    have dxy := difference_identity g.coeff x y (List.range g.length)
    change p.re-q.re=(x.re-y.re)*d.re-(x.im-y.im)*d.im ∧
      p.im-q.im=(x.re-y.re)*d.im+(x.im-y.im)*d.re at dxy
    have h₁ : Bound d.re (factor/4) := s.slopeRe x y hx hy
    have h₂ : Bound (d.im+factor) (factor/4) := s.slopeIm x y hx hy
    have dx : Bound (x.re-y.re) r := hr.1
    have dy : Bound (x.im-y.im) r := hr.2
    have xx := times_bound dx h₂
    have xy := times_bound dx h₁
    have yx := times_bound dy h₁
    have yy := times_bound dy h₂
    have kre := cancel p.re
    have kim := cancel p.im
    have jre := cancel q.re
    have jim := cancel q.im
    change Near (x.re+p.im/factor) (y.re+q.im/factor) _ ∧
      Near (x.im-p.re/factor) (y.im-q.re/factor) _
    constructor <;> apply recover <;> unfold Bound at * <;> grind

end Rational

abbrev evaluateDifference (a : Nat → Nat) := Rational.evaluateDifference (fun i => (a i : Rat))
abbrev horner (a : Nat → Nat) := Rational.horner (fun i => (a i : Rat))
abbrev slope (g : Graph) := Rational.slope (naturalRootPolynomial g)
abbrev ValueSlopeBounds (g : Graph) := Rational.ValueSlopeBounds (naturalRootPolynomial g)
theorem value_part (a : Nat → Nat) (x y : QComplex) (is : List Nat) :
    (evaluateDifference a x y is).1 = horner a y is := Rational.value_part _ _ _ _
theorem box_of_valueSlope {g : Graph} (s : ValueSlopeBounds g) : BoxEstimates g :=
  Rational.box_of_valueSlope s

theorem main_of_valueSlope (count : PartitionEstimates) (s : ValueSlopeBounds witness) :
    MainStatement := main_of_estimates count (box_of_valueSlope s)

end GraphicKL.Localization
