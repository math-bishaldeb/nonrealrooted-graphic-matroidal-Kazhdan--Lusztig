import GraphicKL.MainStatement
import GraphicKL.Mirrored

namespace GraphicKL
namespace Localization

section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option exponentiation.threshold 110000

/-- Rational center on the positive imaginary axis. The integer is the floor
    of 2^100 / sqrt(735). The square has half-width 3 * height * 2^-64. -/
def height : Rat := (46757996795178746762468995347 : Rat) * precision (100+1792)
def radius : Rat := 3 * height * precision 64
def center : QComplex := ⟨0, height⟩
def factor : Rat := 2 * ((2 : Rat)^96768) * height

def Close (x y : QComplex) (r : Rat) : Prop := Near x.re y.re r ∧ Near x.im y.im r
def InBox (z : QComplex) : Prop := Close z center radius

private def half : Nat → Rat
  | 0 => 1
  | n+1 => half n * (1/2 : Rat)

private theorem half_pos (n : Nat) : 0 < half n := by
  induction n with
  | zero => exact of_decide_eq_true (by rfl)
  | succ n ih =>
    exact Rat.mul_pos ih (by grind : (0 : Rat) < 1 / 2)

private theorem half_cancel (n : Nat) : half n * (2:Rat)^n = 1 := by
  induction n with
  | zero => simp only [half, Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    rw [half, Rat.pow_succ]
    grind

private theorem half_eq (n : Nat) : half n = precision n := by
  have hp := Rat.pow_pos (n := n) (of_decide_eq_true (by rfl) : (0 : Rat) < 2)
  have hn : (2:Rat)^n ≠ 0 := by grind
  rw [precision, ← half_cancel n, Rat.mul_div_cancel hn]

private theorem half_add (m n : Nat) : half (m+n) = half m * half n := by
  induction n with
  | zero => simp [half]
  | succ n ih => rw [Nat.add_succ, half, ih, half]; grind

private theorem precisionPositive (n : Nat) : 0 < precision n :=
  half_eq n ▸ half_pos n

private theorem heightPositive : 0 < height :=
  Rat.mul_pos (of_decide_eq_true (by rfl)) (precisionPositive (100 + 1792))

private theorem halfLeOne (n : Nat) : half n ≤ 1 := by
  induction n with
  | zero =>
    change (1 : Rat) ≤ 1
    exact of_decide_eq_true (by rfl)
  | succ n ih =>
    change half n * (1 / 2 : Rat) ≤ 1
    have halfNonneg : (0 : Rat) ≤ 1 / 2 := by grind
    calc
      half n * (1 / 2 : Rat) ≤ 1 * (1 / 2 : Rat) :=
        Rat.mul_le_mul_of_nonneg_right ih halfNonneg
      _ ≤ 1 := by rw [Rat.one_mul]; grind

private theorem heightBound : height ≤ 1 / 2 := by
  have shortBound :
      (46757996795178746762468995347 : Rat) * precision 100 ≤ 1 / 2 := by
    simp [precision] <;> grind

  have shortNonneg :
      0 ≤ (46757996795178746762468995347 : Rat) * precision 100 := by
    exact Rat.mul_nonneg (of_decide_eq_true (by rfl))
      (by have hp := precisionPositive 100; grind)
  unfold height
  rw [← half_eq (100 + 1792), half_add 100 1792, half_eq 100, ← Rat.mul_assoc]
  calc
    _ ≤ ((46757996795178746762468995347 : Rat) * precision 100) * 1 :=
      Rat.mul_le_mul_of_nonneg_left (halfLeOne 1792) shortNonneg
    _ ≤ 1 / 2 := by simpa only [Rat.mul_one] using shortBound

private theorem radius_facts :
    0 < radius ∧ 2 * radius ≤ 1 ∧ 0 < height - radius := by
  have radiusPositive : 0 < radius := by
    unfold radius
    have threePositive : (0 : Rat) < 3 := of_decide_eq_true (by rfl)
    exact Rat.mul_pos
      (Rat.mul_pos threePositive heightPositive)
      (precisionPositive 64)

  have scaleBound : (3 : Rat) * precision 64 < 1 := by
    simp [precision] <;> grind

  have radiusLtHeight : radius < height := by
    calc
      radius = (3 * precision 64) * height := by
        unfold radius
        rw [Rat.mul_assoc, Rat.mul_comm height (precision 64), ← Rat.mul_assoc]
      _ < 1 * height := Rat.mul_lt_mul_of_pos_right scaleBound heightPositive
      _ = height := Rat.one_mul _

  have diameterBound : 2 * radius ≤ 1 := by
    have h := heightBound
    grind

  exact ⟨radiusPositive, diameterBound, by grind⟩

private theorem pow_mul_precision_add (m n : Nat) :
    (2 : Rat)^m * precision (m + n) = half n := by
  rw [← half_eq (m + n), half_add]
  have cancel : (2 : Rat)^m * half m = 1 := by
    rw [Rat.mul_comm, half_cancel]
  rw [← Rat.mul_assoc, cancel, Rat.one_mul]

private theorem factor_facts : 0 < factor ∧ factor * precision 100000 ≤ 1 := by
  have twoPositive : (0 : Rat) < 2 := of_decide_eq_true (by rfl)
  have powerPositive : 0 < (2 : Rat)^96768 :=
    Rat.pow_pos (n := 96768) twoPositive
  refine ⟨Rat.mul_pos (Rat.mul_pos twoPositive powerPositive) heightPositive, ?_⟩
  have hcancel : (2 : Rat)^96768 * precision 100000 = half 3232 :=
    pow_mul_precision_add 96768 3232
  have twiceBound : 2 * height ≤ 1 := by
    have h := heightBound
    grind
  have nonneg : 0 ≤ half 3232 := by
    have h := half_pos 3232
    grind
  calc
    factor * precision 100000 = (2 * height) * half 3232 := by
      unfold factor
      rw [Rat.mul_assoc 2 ((2 : Rat)^96768) height,
        Rat.mul_comm ((2 : Rat)^96768) height, ← Rat.mul_assoc 2 height,
        Rat.mul_assoc (2 * height), hcancel]
    _ ≤ 1 * half 3232 := Rat.mul_le_mul_of_nonneg_right twiceBound nonneg
    _ ≤ 1 := by simpa only [Rat.one_mul] using halfLeOne 3232

private theorem close_refl (z : QComplex) (r : Rat) (hr : 0 ≤ r) : Close z z r := by
  unfold Close Near
  grind

private theorem close_trans {x y z : QComplex} {a b : Rat}
    (h : Close x y a) (k : Close y z b) : Close x z (a+b) := by
  unfold Close Near at *
  grind

private theorem close_weaken {x y : QComplex} {a b : Rat} (h : Close x y a)
    (hab : a ≤ b) : Close x y b := by
  unfold Close Near at *
  grind

private theorem close_symm {x y : QComplex} {a : Rat} (h : Close x y a) :
    Close y x a := by
  unfold Close Near at *
  grind

private theorem box_band {z : QComplex} (h : InBox z) :
    0 < z.im ∧ (1-precision 62)^2 + precision 65 ≤
      735*((2:Rat)^1792*z.im)^2 ∧
    735*((2:Rat)^1792*z.im)^2 ≤ (1+precision 62)^2 - precision 65 := by
  have ybounds := h.2
  change -radius ≤ z.im-height ∧ z.im-height ≤ radius at ybounds
  let lo := (2:Rat)^1792 * (height-radius)
  let hi := (2:Rat)^1792 * (height+radius)
  let u := (2:Rat)^1792 * z.im
  have pos := radius_facts.2.2
  have hy : 0 < z.im := by grind
  have l : height-radius ≤ z.im := by grind
  have r : z.im ≤ height+radius := by grind
  have powerPositive : 0 < (2 : Rat)^1792 :=
    Rat.pow_pos (n := 1792) (of_decide_eq_true (by rfl) : (0 : Rat) < 2)
  have powpos : 0 ≤ (2 : Rat)^1792 := by grind
  have ll : lo ≤ u := Rat.mul_le_mul_of_nonneg_left l powpos
  have rr : u ≤ hi := Rat.mul_le_mul_of_nonneg_left r powpos
  have lpos : 0 ≤ lo := by
    have hp : 0 ≤ height - radius := by grind
    exact Rat.mul_nonneg powpos hp
  have upos : 0 ≤ u := by grind
  have hpos : 0 ≤ hi := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right ll lpos
  have h2 := Rat.mul_le_mul_of_nonneg_left ll upos
  have h3 := Rat.mul_le_mul_of_nonneg_right rr upos
  have h4 := Rat.mul_le_mul_of_nonneg_left rr hpos
  let y : Rat := (46757996795178746762468995347 : Rat) * precision 100
  let delta : Rat := 3 * y * precision 64
  have scaledHeight : (2 : Rat)^1792 * height = y := by
    unfold height y
    have hcancel : (2 : Rat)^1792 * precision (100 + 1792) = half 100 :=
      pow_mul_precision_add 1792 100
    rw [← Rat.mul_assoc, Rat.mul_comm ((2 : Rat)^1792)
      (46757996795178746762468995347 : Rat), Rat.mul_assoc, hcancel, half_eq]
  have scaledRadius : (2 : Rat)^1792 * radius = delta := by
    unfold radius delta
    rw [← Rat.mul_assoc, ← Rat.mul_assoc,
      Rat.mul_comm ((2 : Rat)^1792) 3, Rat.mul_assoc 3, scaledHeight]
  have loEq : lo = y - delta := by
    unfold lo
    rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, scaledHeight, scaledRadius,
      ← Rat.sub_eq_add_neg]
  have hiEq : hi = y + delta := by
    unfold hi
    rw [Rat.mul_add, scaledHeight, scaledRadius]
  have bl : (1-precision 62)^2 + precision 65 ≤ 735*(lo*lo) := by
    rw [loEq]
    simp [y, delta, precision] <;> grind
  have br : 735*(hi*hi) ≤ (1+precision 62)^2 - precision 65 := by
    rw [hiEq]
    simp [y, delta, precision] <;> grind
  change 0 < z.im ∧ _ ≤ 735*u^2 ∧ 735*u^2 ≤ _
  grind

namespace Rational

/-- Fixed-slope Newton map z - i P(z)/factor. -/
def step (g : RootPolynomial) (z : QComplex) : QComplex :=
  let value := g.eval z
  ⟨z.re + value.im/factor, z.im - value.re/factor⟩

def orbit (g : RootPolynomial) : Nat → QComplex
  | 0 => center
  | n+1 => step g (orbit g n)

/-- Conditions on a bounded square of rational points. Neither condition
    quantifies over roots, limits or Cauchy representatives. -/
structure BoxEstimates (g : RootPolynomial) : Prop where
  atCenter : Close (step g center) center (radius/2)
  lipschitz : ∀ x y, InBox x → InBox y → ∀ r, Close x y r →
    Close (step g x) (step g y) (r*(1/2 : Rat))

private theorem stays {g : RootPolynomial} (b : BoxEstimates g) (n : Nat) : InBox (orbit g n) := by
  have hr := radius_facts.1
  have hc : InBox center := close_refl _ _ (by grind)
  induction n with
  | zero => exact hc
  | succ n ih =>
    have h := b.lipschitz _ _ ih hc radius ih
    exact close_weaken (close_trans h b.atCenter) (by grind)

private theorem rate {g : RootPolynomial} (b : BoxEstimates g) (k : Nat) :
    ∀ n m, k ≤ n → k ≤ m → Close (orbit g n) (orbit g m) (half k) := by
  induction k with
  | zero =>
    intro n m _ _
    have h := close_trans (stays b n) (close_symm (stays b m))
    have hr := radius_facts.2.1
    exact close_weaken h (by change radius+radius ≤ 1; grind)
  | succ k ih =>
    intro n m hn hm
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        exact b.lipschitz _ _ (stays b n) (stays b m) _
          (ih n m (by omega) (by omega))

private theorem residual {g : RootPolynomial} (b : BoxEstimates g) :
    g.LimitIsRoot (orbit g) := by
  intro k
  let j := k+100000
  refine ⟨j, ?_⟩
  intro n hn
  have h := rate b j (n+1) n (by omega) hn
  change Close (step g (orbit g n)) (orbit g n) (half j) at h
  let v := g.eval (orbit g n)
  have h₁ := h.1
  have h₂ := h.2
  change -half j ≤ ((orbit g n).re + v.im/factor) - (orbit g n).re ∧
    ((orbit g n).re + v.im/factor) - (orbit g n).re ≤ half j at h₁
  change -half j ≤ ((orbit g n).im - v.re/factor) - (orbit g n).im ∧
    ((orbit g n).im - v.re/factor) - (orbit g n).im ≤ half j at h₂
  have fp := factor_facts.1
  have fn : factor ≠ 0 := by grind
  have f0 : 0 ≤ factor := by grind
  have bound : half j * factor ≤ precision k := by
    have f := factor_facts.2
    rw [← half_eq] at f
    have h0 := half_pos k
    have hmul := Rat.mul_le_mul_of_nonneg_left f (by grind : 0 ≤ half k)
    change half (k+100000) * factor ≤ precision k
    rw [half_add, ← half_eq k]
    grind
  have scaled (x : Rat) (lo : -half j ≤ x/factor) (hi : x/factor ≤ half j) :
      Near x 0 (precision k) := by
    have p := Rat.mul_le_mul_of_nonneg_right lo f0
    have q := Rat.mul_le_mul_of_nonneg_right hi f0
    rw [Rat.div_mul_cancel fn] at p q
    unfold Near
    grind
  exact ⟨scaled v.re (by grind) (by grind), scaled v.im (by grind) (by grind)⟩

theorem locatedOrbit_of_box {g : RootPolynomial} (b : BoxEstimates g) :
    (∀ n, InBox (orbit g n)) ∧ ComplexCauchy (orbit g) ∧ UpperBand (orbit g) ∧
      g.LimitIsRoot (orbit g) ∧ g.LimitIsRoot (conjugateSeq (orbit g)) := by
  have root := residual b
  refine ⟨stays b, ?_, ?_, root, RootPolynomial.conjugate_is_root root⟩
  · intro k
    refine ⟨k, ?_⟩
    intro n m hn hm
    change Close (orbit g n) (orbit g m) (precision k)
    rw [← half_eq k]
    exact rate b k n m hn hm
  · refine ⟨precision 65, precisionPositive 65, 0, ?_⟩
    intro n _
    exact box_band (stays b n)

theorem locatedPair_of_box {g : RootPolynomial} (b : BoxEstimates g) : g.HasLocatedPair :=
  ⟨orbit g,(locatedOrbit_of_box b).2⟩

end Rational

abbrev step (g : Graph) := Rational.step (naturalRootPolynomial g)
abbrev orbit (g : Graph) := Rational.orbit (naturalRootPolynomial g)
abbrev BoxEstimates (g : Graph) := Rational.BoxEstimates (naturalRootPolynomial g)

theorem locatedPair_of_box {g : Graph} (b : BoxEstimates g) : HasLocatedConjugatePair g :=
  Rational.locatedPair_of_box b

theorem main_of_estimates (partitions : PartitionEstimates) (box : BoxEstimates witness) :
    MainStatement :=
  ⟨order_eq, edge_count_eq, width31, not_logConcave_of_flatBounds
    (flatBounds_of_partitionEstimates partitions), locatedPair_of_box box⟩

end

end Localization
end GraphicKL
