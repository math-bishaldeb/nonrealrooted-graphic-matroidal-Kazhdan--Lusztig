import GraphicKL.Certificate

namespace GraphicKL

/-- Contributions of the non-discrete connected partitions to a Z coefficient.
    The fuel is precisely the fuel handed to the quotients by coeffFuel. -/
def properZ (fuel : Nat) (g : Graph) (j : Nat) : Nat :=
  let proper := (partitions g.order).filter fun p =>
    decide (blockCount p < g.order) &&
    (List.range (blockCount p)).all (fun b => connectedBlock g (members p b))
  (proper.map fun p =>
    let d := g.order - blockCount p
    if d ≤ j then coeffFuel fuel (quotient g p) (j-d) else 0).sum

theorem split_coefficient {g : Graph} {i : Nat}
    (rankPos : 1 < g.order) (low : 2*i < g.order-1) :
    klCoeff g i = properZ g.order g (g.order-1-i) - properZ g.order g i := by
  have h₁ : ¬g.order ≤ 1 := by omega
  have h₂ : ¬2*i ≥ g.order-1 := by omega
  simp only [klCoeff, coeffFuel, ite_eq_right h₁, ite_eq_right h₂, properZ]

abbrev witnessZ (j : Nat) := properZ witness.order witness j

theorem split_witness {i : Nat} (hi : i ≤ 4) :
    klCoeff witness i = witnessZ (100383-i) - witnessZ i := by
  have hr : 1 < witness.order := by rw [order_eq]; decide
  have hl : 2*i < witness.order-1 := by rw [order_eq]; omega
  rw [split_coefficient hr hl]
  have h : witness.order-1 = 100383 := by rw [order_eq]
  rw [h]

/-- Concrete bounds on five sums of connected-partition contributions. The two
    high lower bounds come from the row and column partitions. The two low
    upper bounds control the subtractions. No KL coefficient bounds occur as
    premises outside the contractions that define these partition sums. -/
structure PartitionEstimates : Prop where
  rows : extensions 112 ≤ witnessZ 100381
  lowTwo : witnessZ 2 ≤ prefactor * extensions 240
  highThree : witnessZ 100380 ≤ upper₃
  columns : 735 * extensions 0 ≤ witnessZ 100379
  lowFour : witnessZ 4 ≤ prefactor * extensions 60

section





theorem flatBounds_of_partitionEstimates (h : PartitionEstimates) :
    FlatBounds (klCoeff witness) := by
  have gapTwo : lower₂ ≤ witnessZ 100381 - witnessZ 2 :=
    Nat.le_trans
      (Nat.sub_le_sub_right h.rows (prefactor * extensions 240))
      (Nat.sub_le_sub_left h.lowTwo (witnessZ 100381))
  have gapThree : witnessZ 100380 - witnessZ 3 ≤ upper₃ :=
    Nat.le_trans (Nat.sub_le (witnessZ 100380) (witnessZ 3)) h.highThree
  have gapFour : lower₄ ≤ witnessZ 100379 - witnessZ 4 :=
    Nat.le_trans
      (Nat.sub_le_sub_right h.columns (prefactor * extensions 60))
      (Nat.sub_le_sub_left h.lowFour (witnessZ 100379))

  have hIndex : (100383 : Nat) - 2 = 100381 := rfl
  have hSplit : klCoeff witness 2 = witnessZ 100381 - witnessZ 2 :=
    (split_witness (i := 2) (by decide)).trans
      (congrArg (fun j : Nat => witnessZ j - witnessZ 2) hIndex)

  have hIndexThree : (100383 : Nat) - 3 = 100380 := rfl
  have hSplitThree : klCoeff witness 3 = witnessZ 100380 - witnessZ 3 :=
    (split_witness (i := 3) (by decide)).trans
      (congrArg (fun j : Nat => witnessZ j - witnessZ 3) hIndexThree)

  have hIndexFour : (100383 : Nat) - 4 = 100379 := rfl
  have hSplitFour : klCoeff witness 4 = witnessZ 100379 - witnessZ 4 :=
    (split_witness (i := 4) (by decide)).trans
      (congrArg (fun j : Nat => witnessZ j - witnessZ 4) hIndexFour)

  exact ⟨
    Eq.mpr (congrArg (fun n : Nat => lower₂ ≤ n) hSplit) gapTwo,
    Eq.mpr (congrArg (fun n : Nat => n ≤ upper₃) hSplitThree) gapThree,
    Eq.mpr (congrArg (fun n : Nat => lower₄ ≤ n) hSplitFour) gapFour⟩



end

end GraphicKL
