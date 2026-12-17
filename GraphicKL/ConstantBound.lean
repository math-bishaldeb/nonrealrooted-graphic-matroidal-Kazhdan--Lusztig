import GraphicKL.Mirrored

namespace GraphicKL
namespace ConstantBound

/-- Total weight of a finite list with repetitions. -/
private def mass {α : Type} (f : α → Nat) (xs : List α) : Nat := (xs.map f).sum

private theorem mass_append {α : Type} (f : α → Nat) (xs ys : List α) :
    mass f (xs ++ ys) = mass f xs + mass f ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    change f x + mass f (xs ++ ys) = (f x + mass f xs) + mass f ys
    rw [ih, Nat.add_assoc]

private theorem mass_flatMap {α β : Type} (f : β → Nat) (s : α → List β) (xs : List α) :
    mass f (xs.flatMap s) = mass (fun x => mass f (s x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change mass f (s x ++ xs.flatMap s) = mass f (s x) + mass (fun t => mass f (s t)) xs
    rw [mass_append,ih]

private theorem mass_filter_le {α : Type} (xs : List α) (p : α → Bool) (f h : α → Nat)
    (le_each : ∀ x, p x = true → f x ≤ h x) :
    mass f (xs.filter p) ≤ mass h xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    cases hx : p x with
    | true =>
      simp only [List.filter_cons,hx,ite_true]
      exact Nat.add_le_add (le_each x hx) ih
    | false =>
      simp only [List.filter_cons,hx,Bool.false_eq_true,ite_false]
      change mass f (xs.filter p) ≤ h x + mass h xs
      omega

private def tiny (p : List Nat) : Nat := if blockCount p ≤ 1 then 1 else 0
private def next (p : List Nat) :=
  (List.range (blockCount p + 1)).map (fun x => p++[x])

private theorem count_snoc (p : List Nat) (x : Nat) :
    blockCount (p++[x]) = max (blockCount p) (x+1) := by
  simp [blockCount,List.foldl_append]

private theorem one_child (p : List Nat) : mass tiny (next p) = tiny p := by
  by_cases h : blockCount p ≤ 1
  · have alternatives : blockCount p = 0 ∨ blockCount p = 1 := by omega
    rcases alternatives with h₀ | h₁
    · have labels : List.range (0 + 1) = [0] := by decide
      simp [next, mass, tiny, count_snoc, h₀, labels]
    · have labels : List.range (1 + 1) = [0, 1] := by decide
      simp [next, mass, tiny, count_snoc, h₁, labels]
  · have z (x : Nat) : tiny (p ++ [x]) = 0 := by
      have hx : ¬ max (blockCount p) (x + 1) ≤ 1 :=
        fun hb => h (Nat.le_trans (Nat.le_max_left _ _) hb)
      simp only [tiny, count_snoc, ite_eq_right hx]
    have sumZero (xs : List Nat) :
        mass tiny (xs.map (fun x => p ++ [x])) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        change tiny (p ++ [x]) + mass tiny (xs.map (fun x => p ++ [x])) = 0
        rw [z x, ih]
    calc
      mass tiny (next p) = 0 := sumZero _
      _ = tiny p := (ite_eq_right h).symm

private theorem tiny_mass (n : Nat) : mass tiny (partitions n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mass tiny ((partitions n).flatMap next) = 1
    rw [mass_flatMap]
    simpa only [one_child] using ih

theorem high_eq_zero (fuel : Nat) (g : Graph) (i : Nat) (h : 1 < g.order)
    (hi : g.order-1 ≤ 2*i) : coeffFuel fuel g i = 0 := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [coeffFuel,ite_eq_right (by omega : ¬g.order ≤ 1),ite_eq_left hi]

private theorem small_order (fuel : Nat) (g : Graph) (i : Nat) (h : g.order ≤ 1) :
    coeffFuel fuel g i ≤ 1 := by
  cases fuel with
  | zero => exact Nat.zero_le 1
  | succ fuel =>
    simp only [coeffFuel, ite_eq_left h]
    split
    · exact Nat.le_refl 1
    · exact Nat.zero_le 1


private theorem full_rank_sum (g : Graph) (fuel : Nat) :
    properZ fuel g (g.order-1) ≤ 1 := by
  let pOK := fun p : List Nat => decide (blockCount p < g.order) &&
    (List.range (blockCount p)).all (fun b => connectedBlock g (members p b))
  let f := fun p : List Nat =>
    let d := g.order-blockCount p
    if d ≤ g.order-1 then coeffFuel fuel (quotient g p) (g.order-1-d) else 0
  change mass f ((partitions g.order).filter pOK) ≤ 1
  rw [← tiny_mass g.order]
  apply mass_filter_le
  intro p good
  have hk : blockCount p < g.order := by
    simp [pOK] at good
    exact good.1
  by_cases small : blockCount p ≤ 1
  · have sq : (quotient g p).order ≤ 1 := small
    simp only [f,tiny,ite_eq_left small]
    split
    · exact small_order _ _ _ sq
    · decide
  · have hq : 1 < (quotient g p).order := by change 1 < blockCount p; omega
    have hh : (quotient g p).order-1 ≤ 2*(g.order-1-(g.order-blockCount p)) := by
      change blockCount p-1 ≤ 2*(g.order-1-(g.order-blockCount p))
      omega
    simp [f,tiny,small,high_eq_zero fuel _ _ hq hh]

/-- The bound holds at every recursion depth, including the smaller fuel
    values passed to quotients. -/
theorem constant_le_one_fuel (fuel : Nat) (g : Graph) : coeffFuel fuel g 0 ≤ 1 := by
  cases fuel with
  | zero => exact Nat.zero_le 1
  | succ fuel =>
    by_cases h : g.order ≤ 1
    · exact small_order _ _ _ h
    · have hr : ¬ (2*0 ≥ g.order-1) := by omega
      simp only [coeffFuel, ite_eq_right h, ite_eq_right hr, Nat.sub_zero]
      exact Nat.le_trans (Nat.sub_le _ _) (full_rank_sum g fuel)

/-- The only partitions capable of contributing at mirrored degree rank
    have at most one block. Their total enumeration multiplicity is one. -/
theorem constant_le_one (g : Graph) : klCoeff g 0 ≤ 1 :=
  constant_le_one_fuel _ g

end ConstantBound
end GraphicKL
