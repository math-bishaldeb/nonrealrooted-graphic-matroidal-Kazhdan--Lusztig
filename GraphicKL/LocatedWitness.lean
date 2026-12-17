import GraphicKL.CoreWordSearch
import GraphicKL.OrdinaryLocalization

namespace GraphicKL.LocatedWitness
open PartitionSums FlatSupport Encoding FiveSums CompletedBounds CoreWordSearch
open CompleteQuotients OrdinaryLocalization

private def minorLoss (k : Nat) := if k=4 then 132 else if k=6 then 84 else 38
section Counting
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 101000

private def flag (P : Prop) [Decidable P] : Bool := if P then true else false

private theorem flag_true (P : Prop) [Decidable P] : flag P = true ↔ P := by
  by_cases h : P <;> simp [flag, h]

private def full (k : Nat) (p : List Nat) := flag (blockCount p = k) && covered p
private def peak (k : Nat) (p : List Nat) :=
  full k p && flag (cut (nextLoss k) < cross (coreCode p))
private def rest (k : Nat) (p : List Nat) :=
  full k p && flag (cross (coreCode p) ≤ cut (nextLoss k))
private def minor (k : Nat) (p : List Nat) := flag (blockCount p ≤ k) && !(full k p)

private theorem count_peak (k : Nat) (idx : k=4 ∨ k=6 ∨ k=8) :
    howMany (peak k) ≤ multiplicity k * extensions (best k) := by
  obtain ⟨len,cutoff⟩ := certificate k idx
  have cnt := count_on (nearWords k) (peak k) 0 (cut (best k)) (by
    intro p hp yes
    have d : (blockCount p=k ∧ covered p=true) ∧ cut (nextLoss k)<cross (coreCode p) := by
      simpa only [peak, full, Bool.and_eq_true, flag_true] using yes
    have mem := CoreWordSearch.complete hp k idx (Nat.le_of_eq d.1.1) d.2
    exact ⟨mem,Or.inr d.1.2,cutoff _ mem⟩)
  have cnt' : howMany (peak k) ≤ (nearWords k).length*extensions (best k) := by
    rw [Nat.pow_zero, Nat.mul_one] at cnt
    exact cnt
  exact Nat.le_trans cnt' (Nat.mul_le_mul_right _ len)

private theorem count_rest (k : Nat) : howMany (rest k) ≤ k^32*extensions (nextLoss k) := by
  have cnt := count (rest k) k 0 (cut (nextLoss k)) (by
    intro p _ yes
    have d : (blockCount p=k ∧ covered p=true) ∧ cross (coreCode p) ≤ cut (nextLoss k) := by
      simpa only [rest, full, Bool.and_eq_true, flag_true] using yes
    exact ⟨Nat.le_of_eq d.1.1,Or.inr d.1.2,d.2⟩)
  rw [Nat.pow_zero, Nat.mul_one] at cnt
  exact cnt

private theorem affine_cut (k n x : Nat) (idx : k=4 ∨ k=6 ∨ k=8) (small : n < k)
    (h : 32*204 + x ≤ 100352 + 32*24*n ∧
      32*384 + 2*x ≤ 2*100352 + 32*44*n) :
    x ≤ cut (minorLoss k) := by
  rcases idx with rfl | rfl | rfl <;> simp [cut, minorLoss] <;> grind

private theorem count_minor (k : Nat) (idx : k=4 ∨ k=6 ∨ k=8) :
    howMany (minor k) ≤ slots * extensions (minorLoss k) := by
  have bounds (p : List Nat) (hp : p ∈ flats witness) (ok : minor k p = true) :
      blockCount p ≤ 8 ∧ (blockCount p ≤ 8 ∨ covered p = true) ∧
      PageExtensions.weightedCrossings (Encoding.read (coreCode p)) corePairs ≤
        cut (minorLoss k) := by
    have h : blockCount p ≤ k ∧ full k p = false := by
      simpa [minor, flag_true] using ok
    have act : (active p).length ≤ blockCount p := by
      simpa only [active, List.length_range] using
        (List.length_filter_le (meets p) (List.range (blockCount p)))
    have strict : (active p).length < k := by
      apply Classical.byContradiction
      intro bad
      have back : k ≤ (active p).length := Nat.le_of_not_gt bad
      have num := Nat.le_antisymm h.1 (Nat.le_trans back act)
      have all : covered p = true := by
        apply List.all_eq_true.mpr
        refine full_filter (List.range (blockCount p)) (meets p) ?_
        rw [List.length_range]
        exact Nat.le_trans h.1 back
      have yes : full k p = true := by simp [full, flag, num, all]
      have impossible : false = true := h.2.symm.trans yes
      cases impossible
    have lab (v : Nat) (hv : v < 32) : Encoding.read (coreCode p) v ∈ active p := by
      rw [core_read _ hv]
      obtain ⟨le,hit⟩ := own hp v (by rw [order_eq]; grind)
      exact List.mem_filter.mpr ⟨List.mem_range.mpr le, List.any_eq_true.mpr
        ⟨v, List.mem_range.mpr hv, by simpa using (mem_members.mp hit).2⟩⟩
    have small : k ≤ 8 := by grind
    have cap := Nat.le_trans h.1 small
    have aff := ColumnCharges.affine_core_bound (Encoding.read (coreCode p))
      (active p) (List.nodup_range.filter _) lab (by grind)
    exact ⟨cap, Or.inl cap, affine_cut k _ _ idx strict aff⟩
  exact Encoding.count (minor k) 8 8 (cut (minorLoss k)) bounds

private theorem bucket_bound {α : Type} (xs : List α) (f : α → Nat)
    (u v w : α → Bool) (a b : Nat)
    (h : ∀ x∈xs,f x ≤ (if u x then a else 0) + (if v x then a else 0) +
      (if w x then b else 0)) :
    mass f xs ≤ (xs.filter u).length*a+(xs.filter v).length*a+(xs.filter w).length*b := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    change f x + mass f xs ≤ _
    cases e : u x <;> cases s : v x <;> cases t : w x <;>
      simp [e,s,t,Nat.succ_mul] at head ⊢ <;> grind

private theorem cap (i : Nat) (idx : i=2 ∨ i=3 ∨ i=4) :
    let k := 2*i
    let a := table k (k-1-i)
    H i ≤ multiplicity k * extensions (best k)*a + k^32 * extensions (nextLoss k)*a +
      slots*extensions (minorLoss k)*SignedGap.D := by
  let k := 2*i
  let a := table k (k-1-i)
  have idxK : k=4 ∨ k=6 ∨ k=8 := by dsimp [k]; grind
  have k8 : k ≤ 8 := by grind
  have raw := bucket_bound (flats witness) (mirroredTerm witness.order witness i)
    (peak k) (rest k) (minor k) a SignedGap.D (by
      intro p hp
      rw [mirroredTerm]
      split
      next win =>
        have bk : blockCount p ≤ k := win.2
        have small : (quotient witness p).order ≤ 8 := Nat.le_trans bk k8
        by_cases yes : full k p = true
        · have d : blockCount p = k ∧ covered p = true := by
            simpa only [full, Bool.and_eq_true, flag_true] using yes
          have ordQ : (quotient witness p).order = k := d.1
          have eq := table_correct witness.order (quotient witness p) (blockCount p-1-i)
            (covered_clique p hp d.2) small (proper_order hp)
          have value : coeffFuel witness.order (quotient witness p) (blockCount p-1-i) = a := by
            rw [eq, ordQ, d.1] <;> rfl
          rw [value]
          by_cases high : cut (nextLoss k) < cross (coreCode p)
          · have low := Nat.not_le.mpr high
            simp [peak, rest, minor, yes, flag, high, low]
          · have low := Nat.le_of_not_gt high
            simp [peak, rest, minor, yes, flag, high, low]
        · have no : full k p = false := by
            cases h : full k p with
            | false => rfl
            | true => exact False.elim (yes h)
          have limit : coeffFuel witness.order (quotient witness p) (blockCount p-1-i)
              ≤ SignedGap.D := uniform_small_quotient _ _ _ small
          simpa [peak, rest, minor, no, flag, bk] using limit
      next _ => exact Nat.zero_le _)
  have pos : 0 < i := by grind
  have hr : i < witness.order-1 := by rw [order_eq]; grind
  have mirror : H i = mass (mirroredTerm witness.order witness i) (flats witness) :=
    mirrored_eq (g := witness) witness.order i pos hr
  change H i ≤ _
  rw [mirror]
  exact Nat.le_trans raw (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right a (count_peak k idxK))
      (Nat.mul_le_mul_right a (count_rest k)))
    (Nat.mul_le_mul_right SignedGap.D (count_minor k idxK)))

-- Rearrange only the small multipliers. The extension counts remain variables.
private theorem quadratic_form {x y z t : Nat}
    (h : t ≤ 1*x*1 + 4^32*y*1 + z) : t ≤ x + 4^32*y + z := by
  simpa only [Nat.one_mul, Nat.mul_one] using h

private theorem cubic_form {x y z t : Nat}
    (h : t ≤ 28*x*15 + 6^32*y*15 + z) : t ≤ 420*x + 15*6^32*y + z := by
  rw [Nat.mul_right_comm 28 x 15, Nat.mul_comm (6^32*y) 15,
    ← Nat.mul_assoc 15 (6^32) y] at h
  exact h

private theorem quartic_form {x y z t : Nat}
    (h : t ≤ 1*x*735 + 8^32*y*735 + z) : t ≤ 735*x + 735*8^32*y + z := by
  rw [Nat.one_mul, Nat.mul_comm x 735, Nat.mul_comm (8^32*y) 735,
    ← Nat.mul_assoc 735 (8^32) y] at h
  exact h

theorem caps : MirrorCaps := by
  constructor
  · exact quadratic_form (x := extensions 112) (y := extensions 116)
      (z := slots*extensions 132*SignedGap.D) (t := H 2) (cap 2 (Or.inl rfl))
  · exact cubic_form (x := extensions 60) (y := extensions 64)
      (z := slots*extensions 84*SignedGap.D) (t := H 3) (cap 3 (Or.inr (Or.inl rfl)))
  · exact quartic_form (x := extensions 0) (y := extensions 6)
      (z := slots*extensions 38*SignedGap.D) (t := H 4) (cap 4 (Or.inr (Or.inr rfl)))

end Counting

/-- The actual rational approximants stay inside the specified Cartesian
square, giving an enclosure for the real coordinate as well. -/
theorem square :
    let p := OrdinaryLocalization.polynomial
    let z := Localization.Rational.orbit p
    (∀ n, Localization.InBox (z n)) ∧ ComplexCauchy z ∧ UpperBand z ∧
      p.LimitIsRoot z ∧ p.LimitIsRoot (conjugateSeq z) :=
  Localization.Rational.locatedOrbit_of_box (Localization.Rational.box_of_valueSlope
    (Localization.CoefficientProfile.valueSlope_of_rationalProfile
      (g := OrdinaryLocalization.polynomial) (by change 5≤witness.order+1; rw [order_eq]; simp)
      (OrdinaryLocalization.profile caps)))

/-- The upper and lower zeros are represented by conjugate rational Cauchy
sequences. UpperBand records the strict relative error in the imaginary part. -/
theorem located : OrdinaryLocalization.polynomial.HasLocatedPair := located_of_caps caps

/-- The finite simple connected witness has a strict coefficient violation
and a conjugate pair in the stated band for its ordinary cycle-matroid
Kazhdan–Lusztig polynomial. -/
theorem main :
    Vertices.SimpleConnected witness ∧ witness.order=100384 ∧ edgeList.length=201200 ∧
    HasWidth31 witness ∧ ¬ OrdinaryWitness.LogConcaveInt (OrderedPolynomial.ordinary witness) ∧
      OrdinaryLocalization.polynomial.HasLocatedPair :=
  ⟨Vertices.witness_simple_connected,order_eq,edge_count_eq,width31,OrdinaryWitness.not_log_concave,located⟩

end GraphicKL.LocatedWitness

namespace GraphicKL.LocatedWitness
open Localization Localization.CoefficientProfile Localization.Enclosures
open FiveSums

open Localization.ScalarChecks

section NaturalBounds
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 101000

-- Keep the numerical work in Nat. These inequalities use the actual
-- mirror caps and the two lower bounds from the partition estimates.
private theorem from_difference {a b : Nat} (h : a-b = 0) : a ≤ b := by grind

private theorem qLower : 2^96768 ≤ lower₂ + 2^96705 := by
  apply from_difference
  rfl'

private theorem qUpper :
    extensions 112 + 4^32*extensions 116 + slots*extensions 132*SignedGap.D
      ≤ 2^96768 + 2^96705 := by
  apply from_difference
  rfl'

private theorem cUpper :
    420*extensions 60 + 15*6^32*extensions 64 + slots*extensions 84*SignedGap.D
      ≤ 420*2^98432 + 420*2^98384 := by
  apply from_difference
  rfl'

private theorem fLower : 735*2^100352 ≤ lower₄ + 735*2^100257 := by
  apply from_difference
  rfl'

private theorem fUpper :
    735*extensions 0 + 735*8^32*extensions 6 + slots*extensions 38*SignedGap.D
      ≤ 735*2^100352 + 735*2^100257 := by
  apply from_difference
  rfl'

-- Prove the normalization identities for arbitrary exponents first.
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

private theorem scaled_box {x m r : Nat} {w : Rat}
    (hw : 0 ≤ w) (lo : m ≤ x+r) (hi : x ≤ m+r) :
    (I.mk (w*(m:Rat)) (w*(r:Rat))).contains (w*(x:Rat)) := by
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr lo) hw
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hi) hw
  rw [scale_sum] at a b
  change -(w*(r:Rat)) ≤ w*(x:Rat)-w*(m:Rat) ∧ w*(x:Rat)-w*(m:Rat) ≤ w*(r:Rat)
  grind

private theorem natural_interval (i m r : Nat) {center radius : Rat}
    (lo : m ≤ klCoeff witness i + r) (hi : klCoeff witness i ≤ m + r)
    (mid : weight i * (m:Rat) = center) (err : weight i * (r:Rat) = radius) :
    (I.mk center radius).contains (coefficient (klCoeff witness) i) := by
  have h := scaled_box (TailBound.nonneg_weight i) lo hi
  rw [mid, err] at h
  exact h

private theorem natural_upper (i : Nat) (low : i ≤ 4) :
    klCoeff witness i ≤ H i := by
  have rank : 1 < witness.order := by rw [order_eq]; simp
  have degree : 2*i < witness.order-1 := by rw [order_eq]; grind
  rw [split_coefficient (g := witness) (i := i) rank degree]
  exact Nat.sub_le _ _

/-- The graph recurrence satisfies the same three enclosures using its
    own one-sided tail bound. -/
theorem natural_main : MainStatement := by
  obtain ⟨q, _, r⟩ := flatBounds_of_partitionEstimates CompletedBounds.five_bounds
  apply TailBound.main_of_three_enclosures
  · exact natural_interval 2 (2^96768) (2^96705)
      (Nat.le_trans qLower (Nat.add_le_add_right q _))
      (Nat.le_trans (natural_upper 2 (by simp)) (Nat.le_trans caps.quadratic qUpper))
      (scale_unit 2 96768 rfl) (scale_power 2 96705 63 rfl)
  · have le := Nat.le_trans (natural_upper 3 (by simp)) (Nat.le_trans caps.cubic cUpper)
    refine natural_interval 3 0 (420*2^98432 + 420*2^98384)
      (Nat.zero_le _) ?_ ?_ cubic_scale
    · rw [Nat.zero_add]
      exact le
    · change weight 3 * (0 : Rat) = 0
      exact Rat.mul_zero _
  · exact natural_interval 4 (735*2^100352) (735*2^100257)
      (Nat.le_trans fLower (Nat.add_le_add_right r _))
      (Nat.le_trans (natural_upper 4 (by simp)) (Nat.le_trans caps.quartic fUpper))
      quartic_mid (scale_multiple 4 735 100257 95 rfl)

end NaturalBounds
end GraphicKL.LocatedWitness
