import GraphicKL.Enclosures
import GraphicKL.ScalarChecks

namespace GraphicKL.Localization.CoefficientProfile
open GraphicKL.Localization.Enclosures
open GraphicKL.Localization.ScalarChecks

def S : Rat := precision 1792
def U : Rat := (2:Rat)^1792
def weight : Nat → Rat
  | 0 => precision 93184
  | i+1 => weight i * S
def coefficient (a : Nat → Nat) (i : Nat) : Rat := weight i * (a i : Rat)

def scaled (a : Nat → Rat) (i : Nat) : Rat := weight i * a i

/-- The contraction still works with the elementary two-block bound on the
    linear term. The paper also computes a sharper estimate. -/
def linearEnvelope := precision 2000

def low : List I :=
  [⟨0,e0⟩,⟨0,linearEnvelope⟩,⟨1,e2⟩,⟨0,e3⟩,⟨735,e4⟩]
def tailInterval : I := ⟨0,tail5⟩

/-- All hypotheses in this profile are inequalities on individual coefficients
    in the rescaling F(u) = 2^-93184 P(2^-1792 u). -/
structure RationalProfile (a : Nat → Rat) : Prop where
  c0 : (I.mk 0 e0).contains (scaled a 0)
  c1 : (I.mk 0 linearEnvelope).contains (scaled a 1)
  c2 : (I.mk 1 e2).contains (scaled a 2)
  c3 : (I.mk 0 e3).contains (scaled a 3)
  c4 : (I.mk 735 e4).contains (scaled a 4)
  tail : ∀ i, 5 ≤ i → tailInterval.contains (scaled a i)

private def indices (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => s :: indices (s+1) n

private theorem indices_append (s n : Nat) :
    indices s (n+1) = indices s n ++ [s+n] := by
  induction n generalizing s with
  | zero => simp [indices]
  | succ n ih =>
    change s :: indices (s+1) (n+1) = s :: (indices (s+1) n ++ [s+(n+1)])
    rw [ih (s+1)]
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem indices_zero (n : Nat) : indices 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [indices_append, List.range_succ, ih, Nat.zero_add]

private def scale (r : Rat) (z : QComplex) : QComplex := ⟨r*z.re,r*z.im⟩
private abbrev State := QComplex × QComplex
private abbrev Boxes := CBox × CBox

private def ratStep (x y : QComplex) (b : Rat) (s : State) : State :=
  let v := y.mul s.1
  let d := x.mul s.2
  (⟨b+v.re,v.im⟩,⟨d.re+s.1.re,d.im+s.1.im⟩)

private def boxStep (x y : CBox) (b : I) (s : Boxes) : Boxes :=
  let v := mulC y s.1
  (⟨plus b v.re,v.im⟩,addC (mulC x s.2) s.1)

private def holds (b : Boxes) (s : State) : Prop :=
  b.1.contains s.1 ∧ b.2.contains s.2

private theorem step_sound {xx yy : CBox} {x y : QComplex} {i : I} {a : Rat}
    {b : Boxes} {s : State} (hx : xx.contains x) (hy : yy.contains y)
    (ha : i.contains a) (h : holds b s) :
    holds (boxStep xx yy i b) (ratStep x y a s) := by
  have v := mul_ok hy h.1
  exact ⟨⟨plus_ok ha v.1,v.2⟩,add_ok (mul_ok hx h.2) h.1⟩

private def encloses (a b : I) : Prop :=
  a.mid-a.err ≤ b.mid-b.err ∧ b.mid+b.err ≤ a.mid+a.err
private def enclosesC (a b : CBox) : Prop := encloses a.re b.re ∧ encloses a.im b.im
private def enclosesPair (a b : Boxes) : Prop := enclosesC a.1 b.1 ∧ enclosesC a.2 b.2

private theorem widen {a b : I} {x : Rat} (h : encloses a b) (hx : b.contains x) :
    a.contains x := by unfold encloses I.contains Bound at *; grind
private theorem widenC {a b : CBox} {z : QComplex} (h : enclosesC a b) (hz : b.contains z) :
    a.contains z := ⟨widen h.1 hz.1,widen h.2 hz.2⟩
private theorem widenPair {a b : Boxes} {s : State} (h : enclosesPair a b) (hs : holds b s) :
    holds a s := ⟨widenC h.1 hs.1,widenC h.2 hs.2⟩

private def ball (r : Rat) : CBox := ⟨⟨0,r⟩,⟨0,r⟩⟩
private def bigBox : CBox := ⟨⟨0,R⟩,⟨Y,R⟩⟩
private def smallBox : CBox := exactBox ⟨0,Y⟩
private def tailBoxes : Boxes := (ball (2*tail5),ball (4*tail5))
private def lowerBoxes (input : CBox) := low.foldr (boxStep input input) tailBoxes

private theorem intLeOfToNat (a b : Int)
    (h : Int.ofNat (b - a).toNat = b - a) : a ≤ b := by
  change Int.le a b
  unfold Int.le
  rw [← h]
  exact Int.NonNeg.mk _

private theorem ratLeOfToNat (a b : Rat)
    (h : Int.ofNat (b.num * (a.den : Int) - a.num * (b.den : Int)).toNat =
      b.num * (a.den : Int) - a.num * (b.den : Int)) : a ≤ b :=
  (Rat.le_iff a b).2 (intLeOfToNat _ _ h)

private theorem ratLtOfToNat (a b : Rat)
    (h : Int.ofNat (b.num * (a.den : Int) - (a.num * (b.den : Int) + 1)).toNat =
      b.num * (a.den : Int) - (a.num * (b.den : Int) + 1)) : a < b := by
  apply (Rat.lt_iff a b).2
  change Int.lt _ _
  unfold Int.lt
  exact intLeOfToNat _ _ h

section

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 100000

private theorem interval_checks :
    enclosesPair tailBoxes (zeroBox,zeroBox) ∧
    enclosesPair tailBoxes (boxStep bigBox bigBox tailInterval tailBoxes) ∧
    enclosesPair tailBoxes (boxStep smallBox smallBox tailInterval tailBoxes) ∧
    enclosesC (ball (Y*R)) (lowerBoxes smallBox).1 ∧
    enclosesC ⟨⟨0,Y/2⟩,⟨-2*Y,Y/2⟩⟩ (lowerBoxes bigBox).2 := by
  simp only [enclosesPair, enclosesC, encloses]
  repeat' apply And.intro
  all_goals
    apply ratLeOfToNat
    rfl'

end

private def run (a : Nat → Rat) (x y : QComplex) (ids : List Nat) : State :=
  ids.foldr (fun i s => ratStep x y (scaled a i) s) (⟨0,0⟩,⟨0,0⟩)

private theorem tail_sound {a : Nat → Rat} (h : RationalProfile a) {box : CBox}
    (closed : enclosesPair tailBoxes (boxStep box box tailInterval tailBoxes))
    {x y : QComplex} (hx : box.contains x) (hy : box.contains y) (start n : Nat)
    (hs : 5 ≤ start) : holds tailBoxes (run a x y (indices start n)) := by
  induction n generalizing start with
  | zero =>
    exact widenPair interval_checks.1 ⟨exact_ok _,exact_ok _⟩
  | succ n ih =>
    exact widenPair closed (step_sound hx hy (h.tail start hs) (ih (start+1) (by omega)))

private theorem all_sound {a : Nat → Rat} (h : RationalProfile a) {box : CBox}
    (closed : enclosesPair tailBoxes (boxStep box box tailInterval tailBoxes))
    {x y : QComplex} (hx : box.contains x) (hy : box.contains y) (n : Nat) (hn : 5 ≤ n) :
    holds (lowerBoxes box) (run a x y (indices 0 n)) := by
  obtain ⟨j,hj⟩ : ∃ j, n = j+5 := ⟨n-5,by omega⟩
  subst n
  exact step_sound hx hy h.c0 (step_sound hx hy h.c1 (step_sound hx hy h.c2
    (step_sound hx hy h.c3 (step_sound hx hy h.c4 (tail_sound h closed hx hy 5 j (Nat.le_refl 5))))))

section

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 100000

private theorem scale_constants :
    S*U=1 ∧ U*height=Y ∧ U*radius=R ∧ 0 < U ∧ 0 < weight 0 ∧ 0 < weight 1 ∧
    weight 0*(factor*radius/2)=Y*R ∧ weight 1*factor=2*Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply ratLtOfToNat; rfl') | rfl'

private theorem weight_balance : weight 2 * weight 4 = weight 3 * weight 3 := by
  rfl'

private theorem weight_square_nonneg : 0 ≤ weight 3 * weight 3 := by
  apply ratLeOfToNat
  rfl'

private theorem error_bounds : e2 ≤ 1/2 ∧ e3 ≤ 1/4 ∧ e4 ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply ratLeOfToNat
    rfl'

end

private theorem scaled_identity (a : Nat → Rat) (x y : QComplex) (s n : Nat) :
    run a (scale U x) (scale U y) (indices s n) =
      (scale (weight s) (Rational.evaluateDifference a x y (indices s n)).1,
       scale (weight (s+1)) (Rational.evaluateDifference a x y (indices s n)).2) := by
  induction n generalizing s with
  | zero => simp [indices,run,scale,Rational.evaluateDifference]
  | succ n ih =>
    change ratStep (scale U x) (scale U y) (scaled a s)
      (run a (scale U x) (scale U y) (indices (s+1) n)) = _
    rw [ih (s+1)]
    have hu := scale_constants.1
    simp only [indices, Rational.evaluateDifference, ratStep, scaled, scale, QComplex.mul,
      QComplex.addScalar, weight]
    congr 1 <;> congr 1 <;> grind

private theorem scaled_big {x : QComplex} (h : InBox x) : bigBox.contains (scale U x) := by
  have hc := scale_constants.2.1
  have hr := scale_constants.2.2.1
  have hu : 0 ≤ U := by have := scale_constants.2.2.2.1; grind
  obtain ⟨hre,him⟩ := h
  change -radius ≤ x.re-0 ∧ x.re-0 ≤ radius at hre
  change -radius ≤ x.im-height ∧ x.im-height ≤ radius at him
  have h₁ := Rat.mul_le_mul_of_nonneg_left hre.1 hu
  have h₂ := Rat.mul_le_mul_of_nonneg_left hre.2 hu
  have h₃ := Rat.mul_le_mul_of_nonneg_left him.1 hu
  have h₄ := Rat.mul_le_mul_of_nonneg_left him.2 hu
  change (-R ≤ U*x.re-0 ∧ U*x.re-0 ≤ R) ∧ (-R ≤ U*x.im-Y ∧ U*x.im-Y ≤ R)
  grind

private theorem scaled_center : smallBox.contains (scale U center) := by
  have h : scale U center = ⟨0,Y⟩ := by
    have hh := scale_constants.2.1
    simp [scale,center,hh]
  rw [h]
  exact exact_ok _

private theorem unscale {b t x : Rat} (hb : 0 < b)
    (h : Bound (b*x) (b*t)) : Bound x t := by
  unfold Bound at *
  constructor
  · apply Classical.byContradiction
    intro hn
    have lt : x < -t := by grind
    have := Rat.mul_lt_mul_of_pos_left lt hb
    grind
  · apply Classical.byContradiction
    intro hn
    have lt : t < x := by grind
    have := Rat.mul_lt_mul_of_pos_left lt hb
    grind

theorem valueSlope_of_rationalProfile {g : RootPolynomial} (hn : 5 ≤ g.length) (p : RationalProfile g.coeff) :
    Rational.ValueSlopeBounds g := by
  have hh := all_sound p interval_checks.2.2.1 scaled_center scaled_center g.length hn
  have hc := widenC interval_checks.2.2.2.1 hh.1
  rw [scaled_identity, indices_zero] at hc
  have hv := Rational.value_part g.coeff center center (List.range g.length)
  rw [hv] at hc
  have b0 := scale_constants.2.2.2.2.1
  have b1 := scale_constants.2.2.2.2.2.1
  have cr := scale_constants.2.2.2.2.2.2.1
  have cf := scale_constants.2.2.2.2.2.2.2
  have centerBound (x : Rat) (hx : Bound (weight 0*x-0) (Y*R)) :
      Bound x (factor*radius/2) := by
    apply unscale b0
    rw [cr]
    have hz : weight 0 * x - 0 = weight 0 * x := by grind
    rw [hz] at hx
    exact hx
  have slopeBound {x y : QComplex} (hx : InBox x) (hy : InBox y) :
      Bound (Rational.slope g x y).re (factor/4) ∧ Bound ((Rational.slope g x y).im+factor) (factor/4) := by
    have hh' := all_sound p interval_checks.2.1 (scaled_big hx) (scaled_big hy) g.length hn
    have hs := widenC interval_checks.2.2.2.2 hh'.2
    rw [scaled_identity, indices_zero] at hs
    let d := Rational.slope g x y
    have h₁ := hs.1
    have h₂ := hs.2
    change Bound (weight 1*d.re-0) (Y/2) at h₁
    change Bound (weight 1*d.im-(-2*Y)) (Y/2) at h₂
    change Bound d.re (factor/4) ∧ Bound (d.im+factor) (factor/4)
    constructor <;> apply unscale b1 <;> unfold Bound at * <;> grind
  exact ⟨centerBound _ hc.1, centerBound _ hc.2,
    fun _ _ hx hy => (slopeBound hx hy).1, fun _ _ hx hy => (slopeBound hx hy).2⟩

abbrev Profile (a : Nat → Nat) := RationalProfile (fun i => (a i : Rat))

theorem valueSlope_of_profile {g : Graph} (hn : 5 ≤ g.order+1) (p : Profile (klCoeff g)) :
    ValueSlopeBounds g := valueSlope_of_rationalProfile (g := naturalRootPolynomial g) hn p

theorem not_logConcave_of_profile {a : Nat → Nat} (p : Profile a) : ¬ LogConcave a := by
  intro hlc
  have h := (Rat.natCast_le_natCast.mpr (hlc 2))
  change ((a 2 * a 4 : Nat) : Rat) ≤ ((a 3 * a 3 : Nat) : Rat) at h
  simp only [Rat.natCast_mul] at h
  have w := weight_balance
  have hm := Rat.mul_le_mul_of_nonneg_left h weight_square_nonneg
  have cmp : coefficient a 2 * coefficient a 4 ≤ coefficient a 3 * coefficient a 3 := by
    unfold coefficient
    grind
  have h2 := p.c2
  have h3 := p.c3
  have h4 := p.c4
  change Bound (coefficient a 2-1) e2 at h2
  change Bound (coefficient a 3-0) e3 at h3
  change Bound (coefficient a 4-735) e4 at h4
  have c := error_bounds
  have hs : Bound (coefficient a 3) (1/4) := by unfold Bound at *; grind
  have hsmall := times_bound hs hs
  have t2 : 1/2 ≤ coefficient a 2 := by unfold Bound at *; grind
  have t4 : 1 ≤ coefficient a 4 := by unfold Bound at *; grind
  have pos : 0 ≤ coefficient a 2 := by grind
  have hlarge := Rat.mul_le_mul_of_nonneg_left t4 pos
  unfold Bound at hsmall
  grind

/-- Single graph-specific interface: pointwise bounds on the actual KL
    coefficients imply every conjunct of the original theorem. -/
theorem main_of_profile (p : Profile (klCoeff witness)) : MainStatement := by
  have hn : 5 ≤ witness.order+1 := by rw [order_eq] <;> omega
  exact ⟨order_eq,edge_count_eq,width31,not_logConcave_of_profile p,
    locatedPair_of_box (box_of_valueSlope (valueSlope_of_profile hn p))⟩

end GraphicKL.Localization.CoefficientProfile
