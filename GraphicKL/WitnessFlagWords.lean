import GraphicKL.WitnessFlagGap

namespace GraphicKL.WitnessFlagWords
open WhitneyFlags WitnessFlagGap

/-- Concrete signed flag words for degree 2, 3 or 4. -/
def table : Nat → List (Bool × List Nat)
  | 2 => [
      (true, [2, 0]),
      (true, [3, 1, 0]),
      (false, [3, 2, 0]),
      (false, [100381, 0]),
      (false, [100382, 1, 0]),
      (true, [100382, 100381, 0])]
  | 3 => [
      (true, [3, 0]),
      (true, [4, 1, 0]),
      (false, [4, 3, 0]),
      (true, [5, 2, 0]),
      (true, [5, 3, 1, 0]),
      (false, [5, 3, 2, 0]),
      (false, [5, 3, 0]),
      (false, [5, 4, 1, 0]),
      (true, [5, 4, 3, 0]),
      (false, [100380, 0]),
      (false, [100381, 1, 0]),
      (true, [100381, 100380, 0]),
      (false, [100382, 2, 0]),
      (false, [100382, 3, 1, 0]),
      (true, [100382, 3, 2, 0]),
      (true, [100382, 100380, 0]),
      (true, [100382, 100381, 1, 0]),
      (false, [100382, 100381, 100380, 0])]
  | 4 => [
      (true, [4, 0]),
      (true, [5, 1, 0]),
      (false, [5, 4, 0]),
      (true, [6, 2, 0]),
      (true, [6, 3, 1, 0]),
      (false, [6, 3, 2, 0]),
      (false, [6, 4, 0]),
      (false, [6, 5, 1, 0]),
      (true, [6, 5, 4, 0]),
      (true, [7, 3, 0]),
      (true, [7, 4, 1, 0]),
      (false, [7, 4, 3, 0]),
      (true, [7, 5, 2, 0]),
      (true, [7, 5, 3, 1, 0]),
      (false, [7, 5, 3, 2, 0]),
      (false, [7, 5, 3, 0]),
      (false, [7, 5, 4, 1, 0]),
      (true, [7, 5, 4, 3, 0]),
      (false, [7, 4, 0]),
      (false, [7, 5, 1, 0]),
      (true, [7, 5, 4, 0]),
      (false, [7, 6, 2, 0]),
      (false, [7, 6, 3, 1, 0]),
      (true, [7, 6, 3, 2, 0]),
      (true, [7, 6, 4, 0]),
      (true, [7, 6, 5, 1, 0]),
      (false, [7, 6, 5, 4, 0]),
      (false, [100379, 0]),
      (false, [100380, 1, 0]),
      (true, [100380, 100379, 0]),
      (false, [100381, 2, 0]),
      (false, [100381, 3, 1, 0]),
      (true, [100381, 3, 2, 0]),
      (true, [100381, 100379, 0]),
      (true, [100381, 100380, 1, 0]),
      (false, [100381, 100380, 100379, 0]),
      (false, [100382, 3, 0]),
      (false, [100382, 4, 1, 0]),
      (true, [100382, 4, 3, 0]),
      (false, [100382, 5, 2, 0]),
      (false, [100382, 5, 3, 1, 0]),
      (true, [100382, 5, 3, 2, 0]),
      (true, [100382, 5, 3, 0]),
      (true, [100382, 5, 4, 1, 0]),
      (false, [100382, 5, 4, 3, 0]),
      (true, [100382, 100379, 0]),
      (true, [100382, 100380, 1, 0]),
      (false, [100382, 100380, 100379, 0]),
      (true, [100382, 100381, 2, 0]),
      (true, [100382, 100381, 3, 1, 0]),
      (false, [100382, 100381, 3, 2, 0]),
      (false, [100382, 100381, 100379, 0]),
      (false, [100382, 100381, 100380, 1, 0]),
      (true, [100382, 100381, 100380, 100379, 0])]
  | _ => []

/-- These finite identities use kernel reduction only. -/
theorem table_correct (i : Nat) (h : i=2 ∨ i=3 ∨ i=4) :
    (expansion (i+1) 100383 i).words true [] = table i := by
  rcases h with rfl | rfl | rfl <;> decide

theorem ordinary_eq_table (i : Nat) (h : i=2 ∨ i=3 ∨ i=4) :
    OrderedPolynomial.ordinary witness i = ((table i).map (weighted W)).sum := by
  rw [← table_correct i h, ordinary_from_flags]
  symm
  simpa [flagCoefficient] using
    (Formula.words_correct (expansion (i+1) 100383 i) W true [])

end GraphicKL.WitnessFlagWords
