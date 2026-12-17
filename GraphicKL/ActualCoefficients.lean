import GraphicKL.ConstantBound
import GraphicKL.CoefficientProfile
import GraphicKL.Vertices

namespace GraphicKL.Localization.CoefficientProfile

/-- Estimates only for the nonconstant, degree-admissible coefficients of
    the original graph. Everything in this record refers to klCoeff witness. -/
structure WitnessEstimates : Prop where
  linear : (Enclosures.I.mk 0 ScalarChecks.e1).contains (coefficient (klCoeff witness) 1)
  quadratic : (Enclosures.I.mk 1 ScalarChecks.e2).contains (coefficient (klCoeff witness) 2)
  cubic : (Enclosures.I.mk 0 ScalarChecks.e3).contains (coefficient (klCoeff witness) 3)
  quartic : (Enclosures.I.mk 735 ScalarChecks.e4).contains (coefficient (klCoeff witness) 4)
  higher : ∀ i, 5 ≤ i → i ≤ 50191 → tailInterval.contains (coefficient (klCoeff witness) i)

private theorem ratLeOfToNat (a b : Rat)
    (h : Int.ofNat (b.num * (a.den : Int) - a.num * (b.den : Int)).toNat =
      b.num * (a.den : Int) - a.num * (b.den : Int)) : a ≤ b := by
  apply (Rat.le_iff a b).2
  change Int.le (a.num * (b.den : Int)) (b.num * (a.den : Int))
  change Int.NonNeg (b.num * (a.den : Int) - a.num * (b.den : Int))
  rw [← h]
  exact Int.NonNeg.mk _

section

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 100000

private theorem linearEnvelope_bound : ScalarChecks.e1 ≤ linearEnvelope := by
  apply ratLeOfToNat
  rfl'

private theorem constantEnvelope_nonneg : 0 ≤ ScalarChecks.e0 := by
  apply ratLeOfToNat
  rfl'

private theorem tailEnvelope_nonneg : 0 ≤ ScalarChecks.tail5 := by
  apply ratLeOfToNat
  rfl'

end

theorem main_of_witness_estimates (h : WitnessEstimates) : MainStatement := by
  apply main_of_profile
  have weakLinear : (Enclosures.I.mk 0 linearEnvelope).contains (coefficient (klCoeff witness) 1) := by
    have lh := h.linear
    change Bound (coefficient (klCoeff witness) 1 - 0) ScalarChecks.e1 at lh
    change Bound (coefficient (klCoeff witness) 1 - 0) linearEnvelope
    have le := linearEnvelope_bound
    grind [Bound]
  refine ⟨?_, weakLinear, h.quadratic, h.cubic, h.quartic, ?_⟩
  · have h₀ := ConstantBound.constant_le_one witness
    have cases₀ : klCoeff witness 0 = 0 ∨ klCoeff witness 0 = 1 := by omega
    have nonneg := constantEnvelope_nonneg
    change Bound (ScalarChecks.e0 * (klCoeff witness 0 : Rat) - 0) ScalarChecks.e0
    rcases cases₀ with hz | hz
    · rw [hz]
      change Bound (ScalarChecks.e0 * (0 : Rat) - 0) ScalarChecks.e0
      grind [Bound]
    · rw [hz]
      change Bound (ScalarChecks.e0 * (1 : Rat) - 0) ScalarChecks.e0
      grind [Bound]
  · intro i hi
    by_cases inRange : i ≤ 50191
    · exact h.higher i hi inRange
    · have hr : 1 < witness.order := by rw [order_eq] <;> omega
      have hd : witness.order - 1 ≤ 2*i := by rw [order_eq] <;> omega
      have z : klCoeff witness i = 0 := ConstantBound.high_eq_zero _ _ _ hr hd
      change Bound (weight i * (klCoeff witness i : Rat) - 0) ScalarChecks.tail5
      rw [z]
      change Bound (weight i * (0 : Rat) - 0) ScalarChecks.tail5
      rw [Rat.mul_zero]
      have nonneg := tailEnvelope_nonneg
      grind [Bound]

theorem main_with_simple_connected_graph (h : WitnessEstimates) :
    Vertices.SimpleConnected witness ∧ MainStatement :=
  ⟨Vertices.witness_simple_connected,main_of_witness_estimates h⟩

end GraphicKL.Localization.CoefficientProfile
