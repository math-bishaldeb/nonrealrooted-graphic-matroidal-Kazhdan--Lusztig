import GraphicKL.OrdinaryWitness
import GraphicKL.SignedTail

namespace GraphicKL.OrdinaryLocalization
open Localization Localization.CoefficientProfile Localization.Enclosures Localization.ScalarChecks
open SignedGap

/-- The polynomial at the empty flat of this graph's ordinary cycle matroid. -/
noncomputable def polynomial : RootPolynomial :=
  ⟨witness.order+1, fun i => (OrderedPolynomial.ordinary witness i : Rat)⟩

theorem coeff_eq (i : Nat) : polynomial.coeff i = (SignedKL.coeff witness i : Rat) :=
  congrArg (fun n : Int => (n : Rat)) (OrdinaryWitness.witness_signed i).symm

private theorem bounds_cast {z : Int} {r : Nat} (h : Within z r) :
    -(r : Rat) ≤ (z : Rat) ∧ (z : Rat) ≤ (r : Rat) := by
  exact ⟨by simpa only [Rat.intCast_neg,Rat.intCast_natCast] using Rat.intCast_le_intCast.mpr h.1,
    by simpa only [Rat.intCast_natCast] using Rat.intCast_le_intCast.mpr h.2⟩

section LocalizationProofs
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem centered {z : Int} {c r : Nat} {w : Rat} (hw : 0 ≤ w)
    (h : Within (z - (c : Int)) r) :
    (I.mk (w * (c : Rat)) (w * (r : Rat))).contains (w * (z : Rat)) := by
  obtain ⟨lo, hi⟩ := bounds_cast h
  simp only [Rat.intCast_sub, Rat.intCast_natCast] at lo hi
  have a := Rat.mul_le_mul_of_nonneg_left lo hw
  have b := Rat.mul_le_mul_of_nonneg_left hi hw
  change -(w * (r : Rat)) ≤ w * (z : Rat) - w * (c : Rat) ∧
    w * (z : Rat) - w * (c : Rat) ≤ w * (r : Rat)
  grind

private theorem transfer {i c r : Nat} {m e : Rat}
    (h : Within (SignedKL.coeff witness i - (c : Int)) r)
    (mid : weight i * (c : Rat) = m) (err : weight i * (r : Rat) = e) :
    (I.mk m e).contains (scaled polynomial.coeff i) := by
  have box := centered (TailBound.nonneg_weight i) h
  rw [mid, err] at box
  rw [scaled, coeff_eq]
  exact box

private theorem normalized {i r : Nat} {e : Rat}
    (h : Within (SignedKL.coeff witness i) r) (err : weight i * (r : Rat) = e) :
    (I.mk 0 e).contains (scaled polynomial.coeff i) := by
  refine transfer (i := i) (c := 0) (r := r) ?_ ?_ err
  · simpa only [Int.natCast_zero, Int.sub_zero] using h
  · change weight i * (0 : Rat) = 0
    exact Rat.mul_zero _

theorem constant : (I.mk 0 e0).contains (scaled polynomial.coeff 0) := by
  refine normalized (i := 0) (r := 1) (SignedClique.constant witness) ?_
  change weight 0 * (1 : Rat) = e0
  rw [Rat.mul_one, weight, e0]

private theorem witness_rank : 1 < witness.order := by
  rw [order_eq]
  simp

private theorem small_degree (i : Nat) (h : i ≤ 4) : 2*i < witness.order-1 := by
  rw [order_eq]
  grind

private theorem two_mirror {p : List Nat} (hp : p ∈ FlatSupport.flats witness) :
    if FiveSums.two p then Within (val witness (witness.order-1-1) p) 1
    else val witness (witness.order-1-1) p = 0 := by
  have hi : 1 < witness.order-1 := by rw [order_eq]; simp
  rw [mirror_val 1 (Nat.zero_lt_succ 0) hi hp]
  have test : FiveSums.two p = true ↔ blockCount p ≤ 2 := by simp [FiveSums.two]
  by_cases small : blockCount p ≤ 2
  · rw [ite_eq_left (test.mpr small)]
    by_cases yes : 1+1 ≤ blockCount p ∧ blockCount p ≤ 2*1
    · have idx : blockCount p-1-1 = 0 := by grind
      rw [ite_eq_left yes, idx]
      exact SignedClique.constant _
    · rw [ite_eq_right yes]
      exact SignedGap.zero _
  · have skip : ¬ FiveSums.two p = true := fun h => small (test.mp h)
    have bad : ¬(1+1 ≤ blockCount p ∧ blockCount p ≤ 2*1) := fun h => small h.2
    rw [ite_eq_right skip, ite_eq_right bad]

theorem raw_linear : Within (SignedKL.coeff witness 1) (N₂+base) := by
  have hi := massWithin (FlatSupport.flats witness) (val witness (witness.order-1-1))
    FiveSums.two 1 (fun _ hp => two_mirror hp)
  have cnt : FiveSums.howMany FiveSums.two ≤ N₂ := CompletedBounds.counts.twoBlocks
  have cap : ((FlatSupport.flats witness).filter FiveSums.two).length * 1 ≤ N₂ := by
    rw [Nat.mul_one]
    exact cnt
  have high : Within (SignedKL.proper SignedKL.coeff witness (witness.order-1-1)) N₂ :=
    widen hi cap
  have low : Within (SignedKL.proper SignedKL.coeff witness 1) base := by
    have h := low_witness 1 (Nat.zero_lt_succ 0) (by simp)
    rw [Nat.pow_one, show budget (1-1) = 1 by rfl, Nat.mul_one] at h
    exact h
  rw [SignedKL.low_degree witness witness_rank 1 (small_degree 1 (by simp))]
  exact SignedGap.sub high low

private theorem pow_add_rat (m n : Nat) :
    (2:Rat)^(m+n) = (2:Rat)^m*(2:Rat)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ, ih,
      Rat.pow_succ (2:Rat) n, Rat.mul_assoc]

private theorem rat_power_pos (n : Nat) : (0:Rat) < (2:Rat)^n :=
  Rat.pow_pos (n := n) (by grind : (0:Rat) < 2)

private theorem rat_power_ne (n : Nat) : (2:Rat)^n ≠ 0 := by
  have h := rat_power_pos n
  grind

/-- Cancellation is proved for an arbitrary exponent, not evaluated at
    the large numerical exponents used by the normalization. -/
private theorem precision_cancel (n : Nat) :
    precision n * (2:Rat)^n = 1 :=
  Rat.div_mul_cancel (a := (1:Rat)) (rat_power_ne n)

private theorem rat_cancel_right (a b t : Rat) (ht : t ≠ 0)
    (h : a*t = b*t) : a = b := by
  have hd := congrArg (fun x : Rat => x/t) h
  simpa only [Rat.mul_div_cancel ht] using hd

/-- The four-factor rearrangement is independent of any particular
    numerical value or exponent. -/
private theorem rat_rearrange (a b c d : Rat) :
    (a*b)*(c*d) = (a*c)*(b*d) := by
  calc
    (a*b)*(c*d) = a*(b*(c*d)) := Rat.mul_assoc _ _ _
    _ = a*((b*c)*d) :=
      congrArg (fun x : Rat => a*x) (Rat.mul_assoc b c d).symm
    _ = a*((c*b)*d) :=
      congrArg (fun x : Rat => a*(x*d)) (Rat.mul_comm b c)
    _ = a*(c*(b*d)) :=
      congrArg (fun x : Rat => a*x) (Rat.mul_assoc c b d)
    _ = (a*c)*(b*d) := (Rat.mul_assoc a c (b*d)).symm

private theorem precision_mul (m n : Nat) :
    precision m * precision n = precision (m+n) := by
  apply rat_cancel_right _ _ ((2:Rat)^(m+n)) (rat_power_ne (m+n))
  calc
    (precision m * precision n) * (2:Rat)^(m+n) =
        (precision m * precision n) * ((2:Rat)^m*(2:Rat)^n) :=
      congrArg (fun x : Rat => (precision m * precision n)*x)
        (pow_add_rat m n)
    _ = (precision m*(2:Rat)^m)*(precision n*(2:Rat)^n) :=
      rat_rearrange _ _ _ _
    _ = 1 := by rw [precision_cancel m, precision_cancel n, Rat.one_mul]
    _ = precision (m+n)*(2:Rat)^(m+n) := (precision_cancel (m+n)).symm

private theorem precision_shift (m n : Nat) :
    precision (m+n)*(2:Rat)^m = precision n := by
  apply rat_cancel_right _ _ ((2:Rat)^n) (rat_power_ne n)
  calc
    (precision (m+n)*(2:Rat)^m)*(2:Rat)^n =
        precision (m+n)*((2:Rat)^m*(2:Rat)^n) :=
      Rat.mul_assoc _ _ _
    _ = precision (m+n)*(2:Rat)^(m+n) :=
      congrArg (fun x : Rat => precision (m+n)*x) (pow_add_rat m n).symm
    _ = 1 := precision_cancel (m+n)
    _ = precision n*(2:Rat)^n := (precision_cancel n).symm


private theorem weight_eq (i : Nat) : weight i = precision (93184 + 1792*i) := by
  induction i with
  | zero => rw [weight, Nat.mul_zero, Nat.add_zero]
  | succ i ih =>
    rw [weight, ih, S, precision_mul, Nat.mul_succ, Nat.add_assoc]

private theorem scale_power (i m n : Nat) (h : 93184 + 1792*i = m+n) :
    weight i * ((2^m : Nat) : Rat) = precision n := by
  simp only [weight_eq, h, Rat.natCast_pow, Rat.natCast_ofNat]
  exact precision_shift m n

private theorem scale_multiple (i a m n : Nat) (h : 93184 + 1792*i = m+n) :
    weight i * ((a*2^m : Nat) : Rat) = (a : Rat) * precision n := by
  rw [Rat.natCast_mul, ← Rat.mul_assoc, Rat.mul_comm (weight i) (a : Rat),
    Rat.mul_assoc, scale_power i m n h]

private theorem scale_unit (i m : Nat) (h : 93184 + 1792*i = m) :
    weight i * ((2^m : Nat) : Rat) = 1 := by
  simp only [weight_eq, h, Rat.natCast_pow, Rat.natCast_ofNat]
  exact precision_cancel m

/-- Only the three exceptional mirror sums are needed from the core-count
calculation. The lower estimates for degrees two and four already follow
from the row and column families. -/
structure MirrorCaps : Prop where
  quadratic : FiveSums.H 2 ≤ extensions 112 + 4^32*extensions 116 +
    FiveSums.slots*extensions 132*D
  cubic : FiveSums.H 3 ≤ 420*extensions 60 + 15*6^32*extensions 64 +
    FiveSums.slots*extensions 84*D
  quartic : FiveSums.H 4 ≤ 735*extensions 0 + 735*8^32*extensions 6 +
    FiveSums.slots*extensions 38*D


private def cap2 := extensions 112 + 4^32*extensions 116 + FiveSums.slots*extensions 132*D
private def cap3 := 420*extensions 60 + 15*6^32*extensions 64 + FiveSums.slots*extensions 84*D
private def cap4 := 735*extensions 0 + 735*8^32*extensions 6 + FiveSums.slots*extensions 38*D

private theorem combined {u v : Int} {a b c d : Nat} (le : a ≤ b)
    (hm : Within (u - (a : Int)) c) (hl : Within v d) :
    Within (u-v) (b+c+d) := by
  have hab := Int.ofNat_le.mpr le
  have pos := Int.natCast_nonneg a
  have major : Within u (b+c) := by
    simp only [Within, Int.natCast_add] at hm ⊢
    grind
  exact SignedGap.sub major hl

private theorem estimate {i cap r : Nat} (idx : i=2 ∨ i=3 ∨ i=4)
    (c : FiveSums.H i ≤ cap) (b : budget (i-1) ≤ r) :
    Within (SignedKL.coeff witness i) (cap + errorRadius i + base^i*r) := by
  have hi : i ≤ 4 := by grind
  have pos : 0 < i := by grind
  have low := widen (low_witness i pos hi) (Nat.mul_le_mul_left (base^i) b)
  rw [SignedKL.low_degree witness witness_rank i (small_degree i hi)]
  exact combined c (mirror_difference i idx) low

private theorem around {z : Int} {lo hi c r : Nat}
    (l : (lo : Int) ≤ z) (u : z ≤ (hi : Int))
    (a : c ≤ lo+r) (b : hi ≤ c+r) : Within (z-(c:Int)) r := by
  have left := Int.ofNat_le.mpr a
  have right := Int.ofNat_le.mpr b
  simp only [Int.natCast_add] at left right
  simp only [Within]
  grind

-- Only closed natural-number subtractions are evaluated here.
private theorem le_of_zero {a b : Nat} (h : a-b = 0) : a ≤ b := by grind

section IntegerChecks
set_option exponentiation.threshold 101000

private theorem linear_check : N₂ + base ≤ 2^92976 :=
  by
    apply le_of_zero
    rfl'

private theorem lower_two : 2^96768 ≤ interval₂ + 2^96705 :=
  by
    apply le_of_zero
    rfl'

private theorem upper_two : cap2 + errorRadius 2 + base^2*R₁ ≤ 2^96768 + 2^96705 :=
  by
    apply le_of_zero
    rfl'

private theorem upper_three :
    cap3 + errorRadius 3 + base^3*R₂ ≤ 420*2^98432 + 420*2^98384 :=
  by
    apply le_of_zero
    rfl'

private theorem lower_four : 735*2^100352 ≤ interval₄ + 735*2^100257 :=
  by
    apply le_of_zero
    rfl'

private theorem upper_four :
    cap4 + errorRadius 4 + base^4*R₃ ≤ 735*2^100352 + 735*2^100257 :=
  by
    apply le_of_zero
    rfl'

theorem linear : (I.mk 0 linearEnvelope).contains (scaled polynomial.coeff 1) :=
  normalized (i := 1) (widen raw_linear linear_check) (scale_power 1 92976 2000 rfl)

private theorem tail_scale (i : Nat) :
    weight i * ((2^(92446 + 1792*i) : Nat) : Rat) = tail5 := by
  simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using TailBound.calibrated i

theorem higher (i : Nat) (lo : 5 ≤ i) :
    tailInterval.contains (scaled polynomial.coeff i) := by
  have raw : Within (SignedKL.coeff witness i) (2^(92446 + 1792*i)) := by
    by_cases hi : i ≤ 50191
    · exact SignedTail.raw i lo hi
    · have high : witness.order-1 ≤ 2*i := by rw [order_eq]; grind
      rw [SignedKL.high_degree witness witness_rank i high]
      exact SignedGap.zero _
  exact normalized (i := i) raw (tail_scale i)

private theorem scale_sum (w : Rat) (a b : Nat) :
    w * ((a+b : Nat) : Rat) = w * (a : Rat) + w * (b : Rat) := by
  rw [Rat.natCast_add]
  grind

private theorem cubic_scale :
    weight 3 * ((420*2^98432 + 420*2^98384 : Nat) : Rat) = e3 := by
  rw [scale_sum, scale_multiple 3 420 98432 128 rfl,
    scale_multiple 3 420 98384 176 rfl, e3]
  have prod : precision 128 * precision 48 = precision 176 := precision_mul 128 48
  change 420 * precision 128 + 420 * precision 176 =
    420 * precision 128 * (1 + precision 48)
  have distribute (a b c : Rat) : a*b + a*(b*c) = a*b*(1+c) := by grind
  rw [← prod]
  exact distribute _ _ _

private theorem quartic_mid :
    weight 4 * ((735*2^100352 : Nat) : Rat) = 735 := by
  rw [Rat.natCast_mul, ← Rat.mul_assoc, Rat.mul_comm (weight 4) ((735 : Nat) : Rat),
    Rat.mul_assoc, scale_unit 4 100352 rfl, Rat.mul_one] <;> rfl

theorem profile (c : MirrorCaps) : RationalProfile polynomial.coeff := by
  obtain ⟨q, _, r⟩ := exact_intervals
  refine ⟨constant, linear, ?_, ?_, ?_, higher⟩
  · have h := estimate (i := 2) (cap := cap2) (r := R₁)
      (Or.inl rfl) c.quadratic numeric_budgets.1
    exact transfer (i := 2) (around q h.2 lower_two upper_two)
      (scale_unit 2 96768 rfl) (scale_power 2 96705 63 rfl)
  · have h := estimate (i := 3) (cap := cap3) (r := R₂)
      (Or.inr (Or.inl rfl)) c.cubic numeric_budgets.2.1
    exact normalized (i := 3) (widen h upper_three) cubic_scale
  · have h := estimate (i := 4) (cap := cap4) (r := R₃)
      (Or.inr (Or.inr rfl)) c.quartic numeric_budgets.2.2
    exact transfer (i := 4) (around r h.2 lower_four upper_four)
      quartic_mid (scale_multiple 4 735 100257 95 rfl)

theorem located_of_caps (c : MirrorCaps) : polynomial.HasLocatedPair := by
  have len : 5 ≤ polynomial.length := by
    change 5 ≤ witness.order + 1
    rw [order_eq]
    simp
  exact Rational.locatedPair_of_box (Rational.box_of_valueSlope
    (valueSlope_of_rationalProfile (g := polynomial) len (profile c)))

end IntegerChecks
end LocalizationProofs
end GraphicKL.OrdinaryLocalization
