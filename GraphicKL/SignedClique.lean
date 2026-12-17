import GraphicKL.SignedKL
import GraphicKL.CompleteQuotients

namespace GraphicKL.SignedClique
open FlatSupport PartitionSums CompleteQuotients

theorem cast_sum_at {g : Graph} (d : Nat)
    (compare : ∀ p ∈ flats g, g.order - blockCount p ≤ d →
      SignedKL.coeff (quotient g p) (d - (g.order - blockCount p)) =
        (coeffFuel g.order (quotient g p)
          (d - (g.order - blockCount p)) : Int)) :
    SignedKL.proper SignedKL.coeff g d =
      (properZ g.order g d : Int) := by
  rw [proper_eq, SignedKL.proper]

  have sums {α : Type} (xs : List α)
      (f : α → Int) (h : α → Nat)
      (eq : ∀ x ∈ xs, f x = (h x : Int)) :
      (xs.map f).sum = ((xs.map h).sum : Int) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Int.natCast_add]
      rw [eq x (by simp),
        ih (fun y hy => eq y (by simp [hy]))]

  apply sums
  intro p hp

  change
    (if g.order - blockCount p ≤ d then
      SignedKL.coeff (quotient g p) (d - (g.order - blockCount p))
    else 0) = (term g.order g d p : Int)

  by_cases inRange : g.order - blockCount p ≤ d
  · simp only [term, ite_eq_left inRange]
    exact compare p hp inRange
  · simp only [term, ite_eq_right inRange, Int.natCast_zero]


theorem small_cast (g : Graph) (fuel i : Nat)
    (h : g.order ≤ 1) (pos : 0 < fuel) :
    SignedKL.coeff g i = (coeffFuel fuel g i : Int) := by
  cases fuel with
  | zero => omega
  | succ f =>
    rw [SignedKL.rank_zero g h i, fuel_step, ite_eq_left h]
    by_cases z : i = 0
    · simp only [ite_eq_left z, Int.natCast_one]
    · simp only [ite_eq_right z, Int.natCast_zero]


private theorem constant_mirror (g : Graph)
    (base : 1 < g.order) :
    SignedKL.proper SignedKL.coeff g (g.order - 1) =
      (properZ g.order g (g.order - 1) : Int) := by
  apply cast_sum_at
  intro p hp hd

  let q := quotient g p
  let j := g.order - 1 - (g.order - blockCount p)

  have ord : q.order < g.order := proper_order hp

  change SignedKL.coeff q j =
    (coeffFuel g.order q j : Int)

  by_cases small : q.order ≤ 1
  · exact small_cast q g.order j small (by omega)
  · have k : 1 < q.order := by omega

    have high : q.order - 1 ≤ 2 * j := by
      change blockCount p - 1 ≤
        2 * (g.order - 1 - (g.order - blockCount p))
      change 1 < blockCount p at k
      change blockCount p < g.order at ord
      omega

    have signedZero : SignedKL.coeff q j = 0 :=
      SignedKL.high_degree q k j high

    have natZero : coeffFuel g.order q j = 0 :=
      ConstantBound.high_eq_zero g.order q j k high

    calc
      SignedKL.coeff q j = 0 := signedZero
      _ = (coeffFuel g.order q j : Int) := by
        rw [natZero]
        rfl


private theorem positive_table :
    ∀ n : Fin 9, ∀ i : Fin 4,
      1 < n.val →
      2 * i.val < n.val - 1 →
      0 < table n.val i.val := by
  decide


/-- On a small clique, all coefficients below the degree cutoff are
    strictly positive. Hence the corresponding natural subtractions were
    exact and the integral recurrence gives the same value. -/
theorem agree (g : Graph) (i : Nat)
    (hc : IsClique g) (small : g.order ≤ 8) :
    SignedKL.coeff g i = (klCoeff g i : Int) := by

  let P := fun n =>
    ∀ (k : Graph) (idx : Nat),
      k.order = n →
      IsClique k →
      n ≤ 8 →
      SignedKL.coeff k idx = (klCoeff k idx : Int)

  have aux (n : Nat) : P n := by
    apply Nat.strongRecOn (motive := P) n
    intro n ih k idx ord clique bound

    by_cases tiny : k.order ≤ 1
    · exact small_cast k (k.order + 1) idx tiny (by omega)

    have rank : 1 < k.order := by omega

    by_cases hi : k.order - 1 ≤ 2 * idx
    · have signedZero : SignedKL.coeff k idx = 0 :=
        SignedKL.high_degree k rank idx hi

      have natZero : coeffFuel (k.order + 1) k idx = 0 :=
        ConstantBound.high_eq_zero
          (k.order + 1) k idx rank hi

      change SignedKL.coeff k idx =
        (coeffFuel (k.order + 1) k idx : Int)

      rw [signedZero, natZero]
      rfl

    have lowDegree : 2 * idx < k.order - 1 := by
      omega

    have orderBound : k.order ≤ 8 := by
      omega

    have orderFin : k.order < 9 := by
      omega

    have indexFin : idx < 4 := by
      omega

    have mirrored (d : Nat) :
        SignedKL.proper SignedKL.coeff k d =
          (properZ k.order k d : Int) := by

      apply cast_sum_at
      intro p hp hd

      let q := quotient k p

      have lt : q.order < k.order :=
        proper_order hp

      have cod := (List.mem_filter.mp hp).1

      have eq :=
        ih q.order (by omega)
          q (d - (k.order - blockCount p)) rfl
          (clique_quotient clique cod) (by omega)

      have stable :=
        Palindromic.fuel_irrel
          (q.order + 1) k.order q
          (d - (k.order - blockCount p))
          (by omega) lt

      exact eq.trans
        (congrArg (fun x : Nat => (x : Int)) stable)

    have entry :
        coeffFuel (k.order + 1) k idx =
          table k.order idx :=
      table_correct
        (k.order + 1) k idx clique
        orderBound (by omega)

    have good : 0 < table k.order idx :=
      positive_table
        ⟨k.order, orderFin⟩
        ⟨idx, indexFin⟩
        rank
        lowDegree

    have pos : 0 < klCoeff k idx := by
      change 0 < coeffFuel (k.order + 1) k idx
      rw [entry]
      exact good

    have low :=
      split_coefficient (g := k) (i := idx)
        rank lowDegree

    have ordered :
        properZ k.order k idx ≤
          properZ k.order k (k.order - 1 - idx) := by
      omega

    rw [SignedKL.low_degree k rank idx lowDegree,
        mirrored (k.order - 1 - idx),
        mirrored idx]

    omega

  exact aux g.order g i rfl hc small


private theorem sum_map_zero {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 + (xs.map (fun _ => (0 : Nat))).sum = 0
    rw [Nat.zero_add, ih]


/-- At degree zero only rank-zero quotients can survive in the mirror.
    This comparison does not use coefficient positivity of other minors. -/
theorem constant_agree (g : Graph) :
    SignedKL.coeff g 0 = (klCoeff g 0 : Int) := by

  by_cases tiny : g.order ≤ 1
  · exact small_cast g (g.order + 1) 0 tiny (by omega)

  have base : 1 < g.order := by
    omega

  have lowDegree : 2 * 0 < g.order - 1 := by
    omega

  have loweq := cast_sum_at (g := g) 0 (by
    intro p hp inRange
    have lt := proper_order hp
    omega)

  have zero : properZ g.order g 0 = 0 := by
    rw [proper_eq]

    have e :
        ((flats g).map (term g.order g 0)).sum =
          ((flats g).map (fun _ => (0 : Nat))).sum := by

      apply mass_congr
      intro p hp

      have lt := proper_order hp

      have outside :
          ¬ g.order - blockCount p ≤ 0 := by
        omega

      simp only [term, ite_eq_right outside]

    exact e.trans (sum_map_zero (flats g))

  have high := constant_mirror g base

  have eq :
      klCoeff g 0 = properZ g.order g (g.order - 1) := by
    have split :=
      split_coefficient (g := g) (i := 0)
        base lowDegree

    simpa only [Nat.sub_zero, zero] using split

  calc
    SignedKL.coeff g 0 =
        SignedKL.proper SignedKL.coeff g (g.order - 1) -
        SignedKL.proper SignedKL.coeff g 0 := by
      simpa only [Nat.sub_zero] using
        SignedKL.low_degree g base 0 lowDegree

    _ = (properZ g.order g (g.order - 1) : Int) := by
      simp only [high, loweq, zero,
        Int.natCast_zero, Int.sub_zero]

    _ = (klCoeff g 0 : Int) :=
      congrArg (fun x : Nat => (x : Int)) eq.symm


theorem constant (g : Graph) :
    -(1 : Int) ≤ SignedKL.coeff g 0 ∧
      SignedKL.coeff g 0 ≤ 1 := by
  rw [constant_agree]
  have bound := ConstantBound.constant_le_one g
  omega

end GraphicKL.SignedClique
