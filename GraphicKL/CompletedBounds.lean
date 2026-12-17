import GraphicKL.ColumnCharges

namespace GraphicKL.CompletedBounds
open PartitionSums CompleteQuotients FlatSupport FiveSums Encoding

def meets (p : List Nat) (b : Nat) :=
  (List.range 32).any fun u => p[u]? == some b

def active (p : List Nat) :=
  (List.range (blockCount p)).filter (meets p)

theorem full_filter {α : Type} (xs : List α) (test : α → Bool)
    (h : xs.length ≤ (xs.filter test).length) :
    ∀ x ∈ xs, test x = true := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    have t := List.length_filter_le test xs
    cases e : test x with
    | false =>
      have shorter : xs.length + 1 ≤ (xs.filter test).length := by
        simpa [e] using h
      have impossible : xs.length + 1 ≤ xs.length :=
        Nat.le_trans shorter t
      exact False.elim (Nat.not_succ_le_self _ impossible)
    | true =>
      have rest : xs.length ≤ (xs.filter test).length := by
        simpa [e] using h
      exact List.forall_mem_cons.mpr ⟨e, ih rest⟩

private theorem active_length (p : List Nat) :
    (active p).length ≤ blockCount p := by
  simpa only [active, List.length_range] using
    (List.length_filter_le (meets p) (List.range (blockCount p)))

private theorem core_budgets {p : List Nat}
    (hp : p ∈ flats witness)
    (sixOrLess : blockCount p ≤ 6) :
    ((active p).length ≤ 5 →
      PageExtensions.weightedCrossings (read (coreCode p))
        corePairs ≤ 32 * (3136 - 84)) ∧
    PageExtensions.weightedCrossings (read (coreCode p))
      corePairs ≤ 32 * (3136 - 60) := by

  have v (u : Nat) (hu : u < 32) :
      read (coreCode p) u ∈ active p := by
    rw [core_read _ hu]

    have hv : u < witness.order := by
      rw [order_eq]
      exact Nat.lt_of_lt_of_le hu (by simp : 32 ≤ 100384)

    obtain ⟨hb, hit⟩ := own hp u hv

    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hb, ?_⟩
    apply List.any_eq_true.mpr
    refine ⟨u, List.mem_range.mpr hu, ?_⟩
    simpa using (mem_members.mp hit).2

  have nd : (active p).Nodup := by
    change ((List.range (blockCount p)).filter (meets p)).Nodup
    exact List.nodup_range.filter _

  have cap : (active p).length ≤ 6 :=
    Nat.le_trans (active_length p) sixOrLess

  exact ColumnCharges.core_bound
    (read (coreCode p)) (active p) nd v cap

theorem sixCut : SixCut := by
  intro p hp h

  have six' : blockCount p = 6 ∧ covered p = true := by
    simpa [six] using h

  exact (core_budgets hp (Nat.le_of_eq six'.1)).2

theorem otherCut : OtherCut := by
  intro p hp h

  have a : blockCount p ≤ 6 ∧ six p = false := by
    simpa [other] using h

  have le : (active p).length ≤ blockCount p :=
    active_length p

  apply (core_budgets hp a.1).1

  by_cases small : (active p).length ≤ 5
  · exact small
  · have large : 6 ≤ (active p).length :=
      Nat.lt_of_not_ge small

    have k : blockCount p = 6 :=
      Nat.le_antisymm a.1 (Nat.le_trans large le)

    have full :
        (List.range (blockCount p)).length ≤
          ((List.range (blockCount p)).filter (meets p)).length := by
      change (List.range (blockCount p)).length ≤ (active p).length
      rw [List.length_range, k]
      exact large

    have all : covered p = true :=
      List.all_eq_true.mpr
        (full_filter (List.range (blockCount p)) (meets p) full)

    have yes : six p = true := by
      simp [six, k, all]

    have impossible : true = false :=
      yes.symm.trans a.2

    cases impossible

theorem counts : FiveSums.Counts :=
  counts_of_cuts sixCut otherCut

/-- All five concrete bounds for the actual
connected-partition recurrence. -/
theorem five_bounds : PartitionEstimates :=
  estimates_of_counts_and_lift counts Lifting.witness_lift

/- Closed numerical checks for the prefactors. -/

section

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048

private theorem prefactor_bound :
    prefactor < (2 : Nat)^768 :=
  Nat.blt_eq.mp rfl

private theorem leading_bound :
    (15 * 6^32 + 1 : Nat) < 2^88 :=
  Nat.blt_eq.mp rfl

end

/-- Monotonicity of powers of two with respect
to the exponent. -/
private theorem two_pow_mono (i j : Nat) (h : i ≤ j) :
    (2 : Nat)^i ≤ 2^j :=
  Nat.pow_le_pow_right
    (n := 2) (i := i) (j := j) (by simp) h

/-- Compare a power of two with an extension factor
using only an inequality between exponents. -/
private theorem pow_le_extensions (n loss : Nat)
    (h : n ≤ 32 * (3136 - loss)) :
    (2 : Nat)^n ≤ extensions loss := by
  delta extensions
  exact two_pow_mono n (32 * (3136 - loss)) h

/-- Multiplication of an extension factor by another
power of two. -/
private theorem extension_pow (loss e n : Nat)
    (h : e + 32 * (3136 - loss) = n) :
    (2 : Nat)^e * extensions loss = (2 : Nat)^n := by
  rw [extensions, ← Nat.pow_add, h]

/-- Multiplication by a power of two transforms one
extension factor into another. -/
private theorem extension_scale (loss e target : Nat)
    (h : e + 32 * (3136 - loss) =
      32 * (3136 - target)) :
    (2 : Nat)^e * extensions loss = extensions target := by
  simp only [extensions, ← Nat.pow_add, h]

private theorem extensions_pos (loss : Nat) :
    0 < extensions loss := by
  change 0 < (2 : Nat)^(32 * (3136 - loss))
  exact Nat.two_pow_pos _

section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

attribute [local irreducible] extensions prefactor

/-- Upper bound on the error contribution associated
with loss 84. -/
private theorem error84_bound :
    prefactor * extensions 84 ≤ extensions 60 := by
  have productBound :
      prefactor * extensions 84 ≤
        (2 : Nat)^768 * extensions 84 :=
    Nat.mul_le_mul_right _
      (Nat.le_of_lt prefactor_bound)

  have eq :
      (2 : Nat)^768 * extensions 84 = extensions 60 :=
    extension_scale 84 768 60 rfl

  exact Nat.le_trans productBound (Nat.le_of_eq eq)

/-- Upper bound on the error contribution associated
with loss 60. -/
private theorem error60_bound :
    prefactor * extensions 60 ≤ extensions 0 := by
  have powers :
      (2 : Nat)^768 ≤ 2^1920 :=
    two_pow_mono 768 1920 (by simp)

  have cap : prefactor ≤ (2 : Nat)^1920 :=
    Nat.le_trans (Nat.le_of_lt prefactor_bound) powers

  have productBound :
      prefactor * extensions 60 ≤
        (2 : Nat)^1920 * extensions 60 :=
    Nat.mul_le_mul_right _ cap

  have eq :
      (2 : Nat)^1920 * extensions 60 = extensions 0 :=
    extension_scale 60 1920 0 rfl

  exact Nat.le_trans productBound (Nat.le_of_eq eq)

/-- The cubic upper bound, proved using symbolic
power arithmetic. -/
private theorem upper₃_arithmetic :
    upper₃ < (2 : Nat)^98520 := by

  have sumBound :
      15 * 6^32 * extensions 60 +
        prefactor * extensions 84 ≤
      15 * 6^32 * extensions 60 + extensions 60 :=
    Nat.add_le_add_left error84_bound _

  have factorEq :
      15 * 6^32 * extensions 60 + extensions 60 =
        (15 * 6^32 + 1) * extensions 60 := by
    rw [Nat.add_mul, Nat.one_mul]

  have productBound :
      (15 * 6^32 + 1) * extensions 60 <
        (2 : Nat)^88 * extensions 60 :=
    Nat.mul_lt_mul_of_pos_right leading_bound
      (extensions_pos 60)

  have totalBound :
      15 * 6^32 * extensions 60 +
        prefactor * extensions 84 <
      (2 : Nat)^88 * extensions 60 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans sumBound (Nat.le_of_eq factorEq))
      productBound

  have powerEq :
      (2 : Nat)^88 * extensions 60 = 2^98520 :=
    extension_pow 60 88 98520 rfl

  delta upper₃

  exact Nat.lt_of_lt_of_le totalBound (Nat.le_of_eq powerEq)

/-- Every natural number bounded by the largest extension
factor is strictly below the quartic lower bound. -/
private theorem lower₄_of_le (t : Nat)
    (ht : t ≤ extensions 0) :
    t < lower₄ := by

  have sumBound :
      t + prefactor * extensions 60 ≤
        extensions 0 + extensions 0 :=
    Nat.add_le_add ht error60_bound

  have doubleBound :
      extensions 0 + extensions 0 <
        735 * extensions 0 := by
    rw [← Nat.two_mul]
    exact Nat.mul_lt_mul_of_pos_right
      (by simp : (2 : Nat) < 735)
      (extensions_pos 0)

  have strict :
      t + prefactor * extensions 60 <
        735 * extensions 0 :=
    Nat.lt_of_le_of_lt sumBound doubleBound

  delta lower₄
  exact Nat.lt_sub_of_add_lt strict

/-- The quartic lower bound, obtained through a
symbolic comparison of exponents. -/
private theorem lower₄_at (n : Nat)
    (h : n ≤ 32 * (3136 - 0)) :
    (2 : Nat)^n < lower₄ :=
  lower₄_of_le ((2 : Nat)^n)
    (pow_le_extensions n 0 h)

private theorem lower₄_arithmetic :
    (2 : Nat)^100351 < lower₄ :=
  lower₄_at 100351 (by simp)

section

attribute [local irreducible] klCoeff

theorem coefficient_gap :
    2^78 * (klCoeff witness 3 * klCoeff witness 3) <
      klCoeff witness 2 * klCoeff witness 4 :=
  gap_of_flatBounds
    (flatBounds_of_partitionEstimates five_bounds)

theorem not_log_concave : ¬ LogConcave (klCoeff witness) :=
  not_logConcave_of_gap coefficient_gap

theorem coefficient_thresholds :
    2^96767 < klCoeff witness 2 ∧
      klCoeff witness 3 < 2^98520 ∧
      2^100351 < klCoeff witness 4 := by

  obtain ⟨_, c, r⟩ :=
    flatBounds_of_partitionEstimates five_bounds

  exact ⟨Encoding.quadratic_lower,
    Nat.lt_of_le_of_lt c upper₃_arithmetic,
    Nat.lt_of_lt_of_le lower₄_arithmetic r⟩

end

theorem main_of_root_box
    (h : Localization.BoxEstimates witness) : MainStatement :=
  Localization.main_of_estimates five_bounds h

end

end GraphicKL.CompletedBounds
