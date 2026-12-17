import GraphicKL.ConstantBound

namespace GraphicKL.FlatSupport

/-- All terms in properZ are indexed by this list, without deduplication or
    any change to the order or multiplicity used in the coefficient recursion. -/
def flats (g : Graph) : List (List Nat) :=
  (partitions g.order).filter fun p =>
    decide (blockCount p < g.order) &&
    (List.range (blockCount p)).all (fun b => connectedBlock g (members p b))

def term (fuel : Nat) (g : Graph) (j : Nat) (p : List Nat) : Nat :=
  if g.order-blockCount p ≤ j then
    coeffFuel fuel (quotient g p) (j-(g.order-blockCount p))
  else 0

theorem proper_eq (fuel : Nat) (g : Graph) (j : Nat) :
    properZ fuel g j = ((flats g).map (term fuel g j)).sum := rfl

theorem proper_order {g : Graph} {p : List Nat} (h : p ∈ flats g) :
    blockCount p < g.order := by
  have test := (List.mem_filter.mp h).2
  simp at test
  exact test.1

def mirroredTerm (fuel : Nat) (g : Graph) (i : Nat) (p : List Nat) : Nat :=
  if i+1 ≤ blockCount p ∧ blockCount p ≤ 2*i then
    coeffFuel fuel (quotient g p) (blockCount p-1-i)
  else 0

/-- The degree restriction of the quotient kills every term with too many
    blocks. The rank shift kills every term with too few. -/
theorem term_eq {g : Graph} {p : List Nat} (fuel i : Nat) (hi : 0 < i)
    (hr : i < g.order-1) (h : p ∈ flats g) :
    term fuel g (g.order-1-i) p = mirroredTerm fuel g i p := by
  have hk := proper_order h
  by_cases hl : i+1 ≤ blockCount p
  · have ht : g.order-blockCount p ≤ g.order-1-i := by omega
    have hd : g.order-1-i-(g.order-blockCount p) = blockCount p-1-i := by omega
    simp only [term, ite_eq_left ht, hd, mirroredTerm, hl, true_and]
    by_cases hu : blockCount p ≤ 2*i
    · rw [ite_eq_left hu]
    · rw [ite_eq_right hu]
      apply ConstantBound.high_eq_zero
      · change 1 < blockCount p
        omega
      · change blockCount p-1 ≤ 2*(blockCount p-1-i)
        omega
  · have ht : ¬ g.order-blockCount p ≤ g.order-1-i := by omega
    simp [term, ht, mirroredTerm, hl]

private theorem sum_congr {α : Type} (ps : List α) (a b : α → Nat)
    (h : ∀ p ∈ ps, a p = b p) : (ps.map a).sum = (ps.map b).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [h p (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem mirrored_eq {g : Graph} (fuel i : Nat) (hi : 0 < i) (hr : i < g.order-1) :
    properZ fuel g (g.order-1-i) = ((flats g).map (mirroredTerm fuel g i)).sum := by
  rw [proper_eq]
  exact sum_congr _ _ _ (fun _ hp => term_eq fuel i hi hr hp)

private theorem sum_le_count {α : Type} (xs : List α) (f : α → Nat) (p : α → Bool)
    (h : ∀ x ∈ xs, f x ≤ (if p x = true then 1 else 0)) :
    (xs.map f).sum ≤ (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    cases e : p x <;> simp [e] at head ⊢ <;> omega

/-- The coefficient of t is at most the number of connected bipartitions,
    with each bipartition counted just once in restricted-growth order. -/
theorem linear_le_two_block_flats (g : Graph) (hr : 3 < g.order) :
    klCoeff g 1 ≤ ((flats g).filter (fun p => decide (blockCount p = 2))).length := by
  rw [split_coefficient (by omega) (by omega)]
  apply Nat.le_trans (Nat.sub_le _ _)
  rw [mirrored_eq _ _ (by decide) (by omega)]
  apply sum_le_count
  intro p _
  by_cases h : blockCount p = 2
  · simpa [mirroredTerm,h] using ConstantBound.constant_le_one_fuel g.order (quotient g p)
  · have fail : ¬(1+1 ≤ blockCount p ∧ blockCount p ≤ 2*1) := by omega
    simp [mirroredTerm,h,fail]

theorem witness_linear_le :
    klCoeff witness 1 ≤ ((flats witness).filter (fun p => decide (blockCount p = 2))).length :=
  linear_le_two_block_flats witness (by rw [order_eq]; decide)

end GraphicKL.FlatSupport
