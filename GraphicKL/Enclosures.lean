import GraphicKL.DividedDifference

namespace GraphicKL.Localization
namespace Enclosures

/-- Midpoint and outward error, both exact rationals. -/
structure I where
  mid : Rat
  err : Rat

def I.contains (v : I) (x : Rat) := Bound (x-v.mid) v.err

instance (v : I) (x : Rat) : Decidable (v.contains x) := by
  unfold I.contains
  infer_instance

def mag (x : Rat) : Rat := if x < 0 then -x else x

private theorem mag_bounds (x : Rat) : Bound x (mag x) := by
  unfold mag Bound
  split <;> grind

def point (x : Rat) : I := ⟨x,0⟩
def plus (a b : I) : I := ⟨a.mid+b.mid, a.err+b.err⟩
def minus (a b : I) : I := ⟨a.mid-b.mid, a.err+b.err⟩
def product (a b : I) : I :=
  ⟨a.mid*b.mid, mag a.mid*b.err + a.err*mag b.mid + a.err*b.err⟩

theorem point_ok (x : Rat) : (point x).contains x := by
  unfold I.contains point Bound
  grind

theorem plus_ok {a b : I} {x y : Rat}
    (p : a.contains x) (q : b.contains y) : (plus a b).contains (x+y) := by
  unfold I.contains plus Bound at *
  grind

private theorem minus_ok {a b : I} {x y : Rat}
    (p : a.contains x) (q : b.contains y) : (minus a b).contains (x-y) := by
  unfold I.contains minus Bound at *
  grind

private theorem product_ok {a b : I} {x y : Rat}
    (p : a.contains x) (q : b.contains y) : (product a b).contains (x*y) := by
  have p₁ := times_bound (mag_bounds a.mid) q
  have p₂ := times_bound p (mag_bounds b.mid)
  have p₃ := times_bound p q
  unfold I.contains product Bound at *
  grind

structure CBox where
  re : I
  im : I

def CBox.contains (a : CBox) (z : QComplex) := a.re.contains z.re ∧ a.im.contains z.im
def exactBox (z : QComplex) : CBox := ⟨point z.re,point z.im⟩
def zeroBox : CBox := exactBox ⟨0,0⟩
def square : CBox := ⟨⟨0,radius⟩, ⟨height,radius⟩⟩

def addC (a b : CBox) : CBox := ⟨plus a.re b.re, plus a.im b.im⟩
def mulC (a b : CBox) : CBox :=
  ⟨minus (product a.re b.re) (product a.im b.im),
    plus (product a.re b.im) (product a.im b.re)⟩

theorem exact_ok (z : QComplex) : (exactBox z).contains z :=
  ⟨point_ok _, point_ok _⟩

theorem mul_ok {a b : CBox} {x y : QComplex}
    (p : a.contains x) (q : b.contains y) : (mulC a b).contains (x.mul y) :=
  ⟨minus_ok (product_ok p.1 q.1) (product_ok p.2 q.2),
    plus_ok (product_ok p.1 q.2) (product_ok p.2 q.1)⟩

theorem add_ok {a b : CBox} {x y : QComplex}
    (p : a.contains x) (q : b.contains y) :
    (addC a b).contains ⟨x.re+y.re,x.im+y.im⟩ :=
  ⟨plus_ok p.1 q.1, plus_ok p.2 q.2⟩

/-- Horner's recurrence with enclosures for the value at y and the divided
    difference at (x,y). No inverse of x-y appears, including on the diagonal. -/
def enclose (a : Nat → Nat) (x y : CBox) : List Nat → CBox × CBox
  | [] => (zeroBox,zeroBox)
  | i :: is =>
    let (v,d) := enclose a x y is
    let q := mulC y v
    (⟨plus q.re (point (a i : Rat)),q.im⟩, addC (mulC x d) v)

theorem enclose_sound (a : Nat → Nat) {x y : QComplex} {bx by' : CBox}
    (hx : bx.contains x) (hy : by'.contains y) (is : List Nat) :
    ((enclose a bx by' is).1).contains ((evaluateDifference a x y is).1) ∧
    ((enclose a bx by' is).2).contains ((evaluateDifference a x y is).2) := by
  induction is with
  | nil => exact ⟨exact_ok _,exact_ok _⟩
  | cons i is ih =>
    have v := mul_ok hy ih.1
    have d := add_ok (mul_ok hx ih.2) ih.1
    exact ⟨⟨plus_ok v.1 (point_ok _),v.2⟩,d⟩

def slopeBox (g : Graph) : CBox :=
  (enclose (klCoeff g) square square (List.range (g.order+1))).2

private theorem slope_inside {g : Graph} {x y : QComplex} (hx : InBox x) (hy : InBox y) :
    (slopeBox g).contains (slope g x y) :=
  (enclose_sound (klCoeff g) (bx := square) (by' := square) hx hy _).2

/-- A finite list of rational comparisons. Evaluating this test by expanding
    klCoeff witness directly is infeasible. A compressed coefficient proof is
    required for the actual graph. -/
structure FiniteRootBounds (g : Graph) : Prop where
  valueRe : Bound (evalKL g center).re (factor*radius/2)
  valueIm : Bound (evalKL g center).im (factor*radius/2)
  reLower : -(factor/4) ≤ (slopeBox g).re.mid - (slopeBox g).re.err
  reUpper : (slopeBox g).re.mid + (slopeBox g).re.err ≤ factor/4
  imLower : -(factor/4) ≤ (slopeBox g).im.mid - (slopeBox g).im.err + factor
  imUpper : (slopeBox g).im.mid + (slopeBox g).im.err + factor ≤ factor/4

theorem valueSlope_of_finite {g : Graph} (h : FiniteRootBounds g) : ValueSlopeBounds g := by
  rcases h with ⟨vre,vim,lr,ur,li,ui⟩
  refine ⟨vre,vim,?_,?_⟩
  · intro x y hx hy
    have hh := (slope_inside (g := g) hx hy).1
    unfold I.contains Bound at hh
    grind
  · intro x y hx hy
    have hh := (slope_inside (g := g) hx hy).2
    unfold I.contains Bound at hh
    grind

theorem main_of_finite_bounds (count : PartitionEstimates) (root : FiniteRootBounds witness) :
    MainStatement := main_of_valueSlope count (valueSlope_of_finite root)

end Enclosures
end GraphicKL.Localization
