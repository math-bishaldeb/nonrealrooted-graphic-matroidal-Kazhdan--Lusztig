import GraphicKL.Polynomial

namespace GraphicKL

/-- Maximum size of the accumulated error prefactor in the flat count. -/
def prefactor : Nat := 5 * 8^32 * 100353^8 * 201201^4 * 2^392
def extensions (loss : Nat) : Nat := 2^(32*(3136-loss))
def lower₂ : Nat := extensions 112 - prefactor * extensions 240
def upper₃ : Nat := 15 * 6^32 * extensions 60 + prefactor * extensions 84
def lower₄ : Nat := 735 * extensions 0 - prefactor * extensions 60


section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option exponentiation.threshold 110000

/-- Closed integer computations. Uses kernel reduction, not native_decide. -/
theorem numeric_gap : 2^78 * (upper₃ * upper₃) < lower₂ * lower₄ := by
  decide

end

def FlatBounds (a : Nat → Nat) : Prop :=
  lower₂ ≤ a 2 ∧ a 3 ≤ upper₃ ∧ lower₄ ≤ a 4

theorem gap_of_flatBounds {a : Nat → Nat} (h : FlatBounds a) :
    2^78 * (a 3 * a 3) < a 2 * a 4 := by
  obtain ⟨h₂,h₃,h₄⟩ := h
  exact Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₃ h₃)) numeric_gap)
    (Nat.mul_le_mul h₂ h₄)

theorem not_logConcave_of_gap {a : Nat → Nat}
    (h : 2^78 * (a 3 * a 3) < a 2 * a 4) : ¬ LogConcave a := by
  intro hlc
  have hsmall : 1 * (a 3 * a 3) ≤ 2^78 * (a 3 * a 3) :=
    Nat.mul_le_mul_right _ (by decide : 1 ≤ (2:Nat)^78)
  rw [Nat.one_mul] at hsmall
  exact (Nat.not_lt_of_ge (Nat.le_trans (hlc 2) hsmall)) h

theorem not_logConcave_of_flatBounds {a : Nat → Nat} (h : FlatBounds a) :
    ¬ LogConcave a := not_logConcave_of_gap (gap_of_flatBounds h)

end GraphicKL
