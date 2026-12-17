import GraphicKL.CompletedBounds
import GraphicKL.ActualCoefficients

namespace GraphicKL.TailBound
open PartitionSums FlatSupport ColumnCharges

section NaturalBounds
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private abbrev A : Nat := 2^34
private abbrev B : Nat := 2^35

theorem filter_sum {α : Type} (xs : List α) (test : α → Bool) (f : α → Nat) :
    mass (fun x => if test x then f x else 0) xs = mass f (xs.filter test) :=
  (CompleteQuotients.mass_filter xs test f).symm

theorem one_per_rank (g : Graph) (k : Nat) (hk : k ≤ g.order) :
    ((flats g).filter (fun p => decide (blockCount p=k))).length ≤
      (1+g.order*g.order)^(g.order-k) := by
  have nd : (flats g).Nodup := (Lifting.distinct_codes _).filter _
  let dst := (partitions g.order).filter
    (fun p => decide (g.order ≤ blockCount p+(g.order-k)))
  let src := (flats g).filter (fun p => decide (blockCount p=k))
  have ndSrc : src.Nodup := nd.filter _
  have incl : src ⊆ dst := by
    intro p hp
    obtain ⟨flat,eq⟩ := List.mem_filter.mp hp
    have eqK : blockCount p = k := by simpa using eq
    have bound : g.order ≤ blockCount p+(g.order-k) := by
      rw [eqK]
      grind
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp flat).1, by simpa using bound⟩
  have card : src.length ≤ dst.length :=
    List.Nodup.length_le_of_subset ndSrc incl
  exact Nat.le_trans card (LowRankCount.partitions_low_rank g.order (g.order-k))

private theorem geometric (n : Nat) :
    mass (fun k => A^(n-k)*B^k) (List.range n) ≤ B^n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.range_succ,append_mass]
    have shift : mass (fun k => A^(n+1-k)*B^k) (List.range n) =
        A*mass (fun k => A^(n-k)*B^k) (List.range n) := by
      rw [scaleMass]
      apply mass_congr
      intro k hk
      have ke := List.mem_range.mp hk
      rw [show n+1-k = n-k+1 by grind,Nat.pow_succ]
      ac_rfl
    rw [shift]
    change A*_ + (A^(n+1-n)*B^n+0) ≤ B^(n+1)
    have step := Nat.mul_le_mul_left A ih
    have base : B = A+A := by simp [A,B]
    have exactSum : A*B^n + A*B^n = B^(n+1) := by
      rw [← Nat.add_mul,← base,Nat.pow_succ,Nat.mul_comm]
    simpa only [show n+1-n=1 by grind,Nat.pow_one,Nat.add_zero,← exactSum] using
      Nat.add_le_add step (Nat.le_refl (A*B^n))

/-- Bound the contribution at the next level separately by quotient order.
    The number of partitions dropping d ranks is at most (1+n²)^d. -/
theorem quotient_bound (fuel : Nat) (g : Graph) (i : Nat) (cap : g.order ≤ 100384) :
    coeffFuel fuel g i ≤ B^g.order := by
  induction fuel generalizing g i with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [fuel_step]
    split
    next _ =>
      have pos : 0 < B^g.order := Nat.pow_pos (by simp)
      split
      · exact pos
      · exact Nat.zero_le _
    split
    next _ => exact Nat.zero_le _
    apply Nat.le_trans (Nat.sub_le _ _)
    rw [proper_eq]
    let f := term fuel g (g.order-1-i)
    let bucket := fun (k : Nat) (p : List Nat) => if blockCount p=k then f p else 0
    have splitSum : mass f (flats g) =
        mass (fun k => mass (bucket k) (flats g)) (List.range g.order) := by
      rw [swapMass]
      apply mass_congr
      intro p hp
      have eq := oneHot (bs := List.range g.order) List.nodup_range (blockCount p) (f p)
      simpa [bucket,List.mem_range.mpr (proper_order hp)] using eq.symm
    apply Nat.le_trans _ (geometric g.order)
    rw [show ((flats g).map (term fuel g (g.order-1-i))).sum = _ from splitSum]
    apply monotone
    intro k hk
    have small := List.mem_range.mp hk
    let test := fun p : List Nat => decide (blockCount p=k)
    have ea : 1+g.order*g.order ≤ A :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul cap cap) 1)
        (by simp [A])
    have num : ((flats g).filter test).length ≤ A^(g.order-k) :=
      Nat.le_trans (one_per_rank g k (Nat.le_of_lt small))
        (Nat.pow_le_pow_left ea (g.order-k))
    have same : mass (bucket k) (flats g) = mass f ((flats g).filter test) := by
      simpa [test,bucket] using filter_sum (flats g) test f
    rw [same]
    apply Nat.le_trans (mass_le ?_) (Nat.mul_le_mul_right (B^k) num)
    intro p hp
    have eq : blockCount p=k := by simpa [test] using (List.mem_filter.mp hp).2
    change term fuel g (g.order-1-i) p ≤ B^k
    by_cases inside : g.order-blockCount p ≤ g.order-1-i
    · rw [term, ite_eq_left inside]
      have qcap : (quotient g p).order ≤ 100384 := by
        change blockCount p ≤ 100384
        exact Nat.le_trans (Nat.le_of_lt (proper_order (List.mem_filter.mp hp).1)) cap
      have bound := ih (quotient g p) (g.order-1-i-(g.order-blockCount p)) qcap
      have qeq : (quotient g p).order = k := eq
      rw [qeq] at bound
      exact bound
    · rw [term, ite_eq_right inside]
      exact Nat.zero_le _


private theorem support_sum (i : Nat)
    (pos : 0 < i)
    (belowHalf : 2*i < witness.order-1) :
    klCoeff witness i ≤
      (2*i)^32 * 100353^(2*i) * 2^100352 * B^(2*i) := by

  have aux (cut : Nat) (hcut : 100352 ≤ cut) :
      klCoeff witness i ≤
        (2*i)^32 * 100353^(2*i) * 2^cut * B^(2*i) := by

    let q := fun p : List Nat =>
      decide (blockCount p ≤ 2*i)

    let w := mirroredTerm witness.order witness i

    have bounds : ∀ p ∈ flats witness, q p = true →
        blockCount p ≤ 2*i ∧
        (blockCount p ≤ 2*i ∨ FiveSums.covered p = true) ∧
        PageExtensions.weightedCrossings
          (Encoding.read (Encoding.coreCode p))
          corePairs ≤ cut := by

      intro p hp h

      have ok : blockCount p ≤ 2*i := by
        simpa [q] using h

      have sum :=
        CoreCuts.complementary
          (Encoding.read (Encoding.coreCode p))
          corePairs

      rw [construction_numbers.2] at sum

      have crossing :
          PageExtensions.weightedCrossings
            (Encoding.read (Encoding.coreCode p))
            corePairs ≤ 100352 := by
        grind

      exact ⟨ok, Or.inl ok, Nat.le_trans crossing hcut⟩

    have count :=
      Encoding.count q (2*i) (2*i) cut bounds

    rw [split_coefficient
      (by rw [order_eq] <;> simp) belowHalf]

    apply Nat.le_trans (Nat.sub_le _ _)

    rw [mirrored_eq _ _ pos (by grind)]

    have strip :
        mass w (flats witness) =
          mass w ((flats witness).filter q) := by
      rw [← filter_sum]
      apply mass_congr
      intro p hp

      by_cases h : blockCount p ≤ 2*i <;>
        simp [q, h, w, mirroredTerm]

    rw [show
      ((flats witness).map
        (mirroredTerm witness.order witness i)).sum = _
      from strip]

    apply Nat.le_trans
      (mass_le ?_)
      (Nat.mul_le_mul_right (B^(2*i)) count)

    intro p hp

    have yes : blockCount p ≤ 2*i := by
      simpa [q] using (List.mem_filter.mp hp).2

    have order :=
      proper_order (List.mem_filter.mp hp).1

    change mirroredTerm witness.order witness i p ≤ B^(2*i)

    by_cases inside :
        i+1 ≤ blockCount p ∧ blockCount p ≤ 2*i

    · rw [mirroredTerm, ite_eq_left inside]

      have qcap : (quotient witness p).order ≤ 100384 := by
        change blockCount p ≤ 100384
        rw [order_eq] at order
        exact Nat.le_of_lt order

      exact Nat.le_trans
        (quotient_bound _ _ _ qcap)
        (Nat.pow_le_pow_right (by simp) yes)

    · rw [mirroredTerm, ite_eq_right inside]
      exact Nat.zero_le _

  exact aux 100352 (Nat.le_refl 100352)

theorem raw_tail (i : Nat) (lo : 5≤i) (hi : i≤50191) :
    klCoeff witness i ≤ 2^(93184+1792*i-738) := by
  apply Nat.le_trans (support_sum i (by grind) (by rw [order_eq] <;> grind))
  let e := if i=5 then 4 else 17
  have core : 2*i ≤ (2:Nat)^e := by
    by_cases h : i=5 <;> simp [e,h] <;> grind
  have page : 100353 ≤ (2:Nat)^17 := by simp
  have p := Nat.mul_le_mul (Nat.pow_le_pow_left core 32) (Nat.pow_le_pow_left page (2*i))
  apply Nat.le_trans (Nat.mul_le_mul_right (B^(2*i)) (Nat.mul_le_mul_right (2^100352) p))
  change (2^e)^32 * (2^17)^(2*i) * 2^100352 * (2^35)^(2*i) ≤ _
  simp only [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by simp)
  by_cases h : i=5 <;> simp [e,h] <;> grind

end NaturalBounds

end GraphicKL.TailBound

namespace GraphicKL.TailBound
open Localization Localization.CoefficientProfile

section RationalBounds
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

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

private theorem precision_nonneg (n : Nat) : 0 ≤ precision n := by
  have hp := rat_power_pos n
  by_cases h : 0 ≤ precision n
  · exact h
  · have hle : precision n ≤ 0 := by grind
    have scaled := Rat.mul_le_mul_of_nonneg_right hle
      (by grind : 0 ≤ (2:Rat)^n)
    rw [precision_cancel n, Rat.zero_mul] at scaled
    exact False.elim (by grind : False)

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

private theorem S_nonneg : 0 ≤ S := by
  rw [S]
  exact precision_nonneg 1792

private theorem S_cancel : S*(2:Rat)^1792 = 1 := by
  rw [S]
  exact precision_cancel 1792

private theorem tail5_nonneg : (0:Rat) ≤ ScalarChecks.tail5 := by
  rw [ScalarChecks.tail5]
  exact precision_nonneg 738

private theorem weight_zero_eq : weight 0 = ScalarChecks.e0 := by
  rw [weight, ScalarChecks.e0]

theorem nonneg_weight (i : Nat) : 0 ≤ weight i := by
  induction i with
  | zero =>
    rw [weight]
    exact precision_nonneg 93184
  | succ i ih =>
    rw [weight]
    exact Rat.mul_nonneg ih S_nonneg

theorem calibrated (i : Nat) :
    weight i * (2:Rat)^(92446 + 1792*i) = ScalarChecks.tail5 := by
  induction i with
  | zero =>
    rw [weight, ScalarChecks.tail5, Nat.mul_zero, Nat.add_zero]
    simpa only [Nat.reduceAdd] using precision_shift 92446 738
  | succ i ih =>
    have idx : 92446+1792*(i+1)=(92446+1792*i)+1792 := by grind
    rw [weight, idx, pow_add_rat]
    calc
      _ = (weight i*(2:Rat)^(92446+1792*i))*(S*(2:Rat)^1792) :=
        rat_rearrange _ _ _ _
      _ = _ := by rw [ih, S_cancel, Rat.mul_one]

private theorem cast_power_bound {a n : Nat} (h : a ≤ (2:Nat)^n) :
    (a:Rat) ≤ (2:Rat)^n := by
  have cast := Rat.natCast_le_natCast.mpr h
  simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using cast

private theorem zero_center (x r : Rat) (lo : 0 ≤ x) (hi : x ≤ r) :
    (Enclosures.I.mk 0 r).contains x := by
  change -r ≤ x-0 ∧ x-0 ≤ r
  grind

theorem normalized_tail (i : Nat) (lo : 5 ≤ i) (hi : i ≤ 50191) :
    tailInterval.contains (coefficient (klCoeff witness) i) := by
  have index : 93184+1792*i-738 = 92446+1792*i := by grind
  have bound : klCoeff witness i ≤ 2^(92446+1792*i) := by
    simpa only [index] using raw_tail i lo hi
  have upper := cast_power_bound bound
  have high := Rat.mul_le_mul_of_nonneg_left upper (nonneg_weight i)
  rw [calibrated] at high
  have nonnegative : (0:Rat) ≤ (klCoeff witness i : Rat) := by
    simpa using (Rat.natCast_le_natCast.mpr (Nat.zero_le (klCoeff witness i)))
  have low := Rat.mul_nonneg (nonneg_weight i) nonnegative
  change (Enclosures.I.mk 0 ScalarChecks.tail5).contains
    (weight i*(klCoeff witness i : Rat))
  exact zero_center _ _ low high

theorem main_of_four_enclosures
    (linear : (Enclosures.I.mk 0 ScalarChecks.e1).contains (coefficient (klCoeff witness) 1))
    (quadratic : (Enclosures.I.mk 1 ScalarChecks.e2).contains (coefficient (klCoeff witness) 2))
    (cubic : (Enclosures.I.mk 0 ScalarChecks.e3).contains (coefficient (klCoeff witness) 3))
    (quartic : (Enclosures.I.mk 735 ScalarChecks.e4).contains (coefficient (klCoeff witness) 4)) :
    MainStatement :=
  main_of_witness_estimates ⟨linear,quadratic,cubic,quartic,normalized_tail⟩

section SmallScalar
set_option exponentiation.threshold 512

-- 304 bits are sufficient here; the actual slots constant uses 229 bits.
private theorem slots_cap : FiveSums.slots ≤ (2:Nat)^304 := by
  simp [FiveSums.slots]

end SmallScalar

private theorem extension_240 :
    extensions 240 = (2:Nat)^92672 := by
  simp only [extensions, Nat.reduceSub, Nat.reduceMul]


private theorem linear_nat_bound :
    FiveSums.slots * extensions 240 ≤ (2 : Nat)^92976 := by

  have aux (s e a b n : Nat)
      (hs : s ≤ (2 : Nat)^a)
      (he : e = (2 : Nat)^b)
      (idx : a+b = n) :
      s*e ≤ (2 : Nat)^n := by
    calc
      s*e ≤ (2 : Nat)^a*e :=
        Nat.mul_le_mul_right e hs

      _ = (2 : Nat)^a*(2 : Nat)^b :=
        congrArg (fun x : Nat => (2 : Nat)^a*x) he

      _ = (2 : Nat)^(a+b) :=
        (Nat.pow_add 2 a b).symm

      _ = (2 : Nat)^n :=
        congrArg (fun k : Nat => (2 : Nat)^k) idx

  exact aux
    FiveSums.slots
    (extensions 240)
    304 92672 92976
    slots_cap
    extension_240
    (by rfl)

private theorem weight_one_eq :
    weight 1 = precision (93184+1792) := by
  rw [weight, weight, S]
  exact precision_mul 93184 1792

private theorem linear_calibration :
    weight 1*(2:Rat)^92976 = linearEnvelope := by
  rw [weight_one_eq, linearEnvelope]
  simpa only [Nat.reduceAdd] using precision_shift 92976 2000

private theorem linear_scalar :
    weight 1*((FiveSums.slots*extensions 240 : Nat) : Rat) ≤ linearEnvelope := by
  have bound : ((FiveSums.slots*extensions 240 : Nat) : Rat) ≤ (2:Rat)^92976 :=
    cast_power_bound linear_nat_bound
  have scaled := Rat.mul_le_mul_of_nonneg_left bound (nonneg_weight 1)
  rw [linear_calibration] at scaled
  exact scaled

theorem normalized_linear :
    (Enclosures.I.mk 0 linearEnvelope).contains (coefficient (klCoeff witness) 1) := by
  let exactlyTwo := fun p : List Nat => decide (blockCount p=2)
  have nd : (FlatSupport.flats witness).Nodup := (Lifting.distinct_codes _).filter _
  have incl : (FlatSupport.flats witness).filter exactlyTwo ⊆
      (FlatSupport.flats witness).filter FiveSums.two := by
    intro p hp
    have h : blockCount p=2 := by simpa [exactlyTwo] using (List.mem_filter.mp hp).2
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hp).1,by simp [FiveSums.two,h]⟩
  have ndTwo : ((FlatSupport.flats witness).filter exactlyTwo).Nodup :=
    nd.filter _
  have card : ((FlatSupport.flats witness).filter exactlyTwo).length ≤
      ((FlatSupport.flats witness).filter FiveSums.two).length :=
    List.Nodup.length_le_of_subset ndTwo incl
  have upper : klCoeff witness 1 ≤ FiveSums.slots*extensions 240 :=
    Nat.le_trans FlatSupport.witness_linear_le (Nat.le_trans card Encoding.twoBlocks)
  have rat := Rat.natCast_le_natCast.mpr upper
  have inc := Rat.mul_le_mul_of_nonneg_left rat (nonneg_weight 1)
  have nonneg : (0:Rat) ≤ (klCoeff witness 1 : Rat) := by
    simpa using (Rat.natCast_le_natCast.mpr (Nat.zero_le (klCoeff witness 1)))
  have left := Rat.mul_nonneg (nonneg_weight 1) nonneg
  have right : weight 1*(klCoeff witness 1 : Rat) ≤ linearEnvelope := by
    exact Rat.le_trans inc linear_scalar
  change (Enclosures.I.mk 0 linearEnvelope).contains
    (weight 1*(klCoeff witness 1 : Rat))
  exact zero_center _ _ left right

theorem main_of_three_enclosures
    (quadratic : (Enclosures.I.mk 1 ScalarChecks.e2).contains (coefficient (klCoeff witness) 2))
    (cubic : (Enclosures.I.mk 0 ScalarChecks.e3).contains (coefficient (klCoeff witness) 3))
    (quartic : (Enclosures.I.mk 735 ScalarChecks.e4).contains (coefficient (klCoeff witness) 4)) :
    MainStatement := by
  apply main_of_profile
  refine ⟨?_,normalized_linear,quadratic,cubic,quartic,?_⟩
  · have hn := ConstantBound.constant_le_one witness
    have h : (klCoeff witness 0 : Rat) ≤ 1 := by
      simpa only [Rat.natCast_ofNat] using (Rat.natCast_le_natCast.mpr hn)
    have hn0 : (0:Rat) ≤ (klCoeff witness 0 : Rat) := by
      simpa using (Rat.natCast_le_natCast.mpr (Nat.zero_le (klCoeff witness 0)))
    have lo := Rat.mul_nonneg (nonneg_weight 0) hn0
    have hi := Rat.mul_le_mul_of_nonneg_left h (nonneg_weight 0)
    have hi' : weight 0*(klCoeff witness 0 : Rat) ≤ ScalarChecks.e0 := by
      simpa only [Rat.mul_one, ← weight_zero_eq] using hi
    change (Enclosures.I.mk 0 ScalarChecks.e0).contains
      (weight 0*(klCoeff witness 0 : Rat))
    exact zero_center _ _ lo hi'
  · intro i lo
    by_cases hi : i ≤ 50191
    · exact normalized_tail i lo hi
    · have rank : 1 < witness.order := by rw [order_eq] <;> simp
      have high : witness.order-1 ≤ 2*i := by rw [order_eq] <;> grind
      have zero : klCoeff witness i=0 := ConstantBound.high_eq_zero _ _ _ rank high
      change (Enclosures.I.mk 0 ScalarChecks.tail5).contains
        (weight i*(klCoeff witness i : Rat))
      rw [zero]
      change (Enclosures.I.mk 0 ScalarChecks.tail5).contains (weight i*0)
      rw [Rat.mul_zero]
      exact zero_center 0 _ (by simp) tail5_nonneg

end RationalBounds

end GraphicKL.TailBound
