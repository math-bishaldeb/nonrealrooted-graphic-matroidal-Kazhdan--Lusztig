import GraphicKL.DividedDifference

namespace GraphicKL.Localization.ScalarChecks

/-- In the scaled variable u = 2^1792 t, the center is iY. -/
def Y : Rat := 46757996795178746762468995347 * precision 100
def R : Rat := 3 * Y * precision 64
def envelope : Rat := Y+2*R
def absQ (x : Rat) : Rat := if x < 0 then -x else x

/-- Error bounds relative to the coefficients of u²+735u⁴. -/
def e0 := precision 93184
def e1 := 4 * precision 30464
def e2 := precision 63
def e3 := 420 * precision 128 * (1+precision 48)
def e4 := 735 * precision 95
def tail5 := precision 738

def centerError : Rat :=
  absQ (-Y*Y + 735*Y^4) + e0 + e1*Y + e2*Y^2 + e3*Y^3 + e4*Y^4 +
  2*tail5*Y^5

def slopeError : Rat :=
  absQ (4*Y-2940*Y^3) + (2+735*12*envelope^2)*(2*R) +
  e1 + 2*e2*envelope + 3*e3*envelope^2 + 4*e4*envelope^3 +
  10*tail5*envelope^4


section

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 100000

/-- These CLOSED inequalities check the numeric room in the estimates.
    They do not assert coefficient bounds for the graph. -/
theorem margins :
    (6/5 : Rat)*precision 1690*envelope < 1/2 ∧
    centerError < Y*R ∧ slopeError < Y/2 := by
  have intLt (a b : Int)
      (h : Int.ofNat (b - (a + 1)).toNat = b - (a + 1)) : a < b := by
    change Int.lt a b
    unfold Int.lt
    change Int.le (a + 1) b
    unfold Int.le
    rw [← h]
    exact Int.NonNeg.mk _
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [Rat.lt_iff]
    apply intLt
    rfl'

end


end GraphicKL.Localization.ScalarChecks
