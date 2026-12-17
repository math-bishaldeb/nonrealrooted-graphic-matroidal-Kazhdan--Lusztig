import GraphicKL.Palindromic
import GraphicKL.CompletedBounds

namespace GraphicKL.SignedKL
open FlatSupport

/-- Integer contribution of all proper connected flats to one coefficient
    of the Z-polynomial. The discrete partition is added in zCoeff. -/
def proper (a : Graph → Nat → Int) (g : Graph) (i : Nat) : Int :=
  ((flats g).map fun p =>
    let d := g.order - blockCount p
    if d ≤ i then a (quotient g p) (i-d) else 0).sum

def zCoeff (a : Graph → Nat → Int) (g : Graph) (i : Nat) : Int :=
  a g i + proper a g i

private def step (a : Graph → Nat → Int) (g : Graph) (i : Nat) : Int :=
  if g.order ≤ 1 then (if i=0 then 1 else 0)
  else if g.order-1 ≤ 2*i then 0
  else proper a g (g.order-1-i) - proper a g i

private def fuel : Nat → Graph → Nat → Int
  | 0, _, _ => 0
  | n+1, g, i => step (fuel n) g i

/-- Integral solution of the palindromic recurrence on the project's
    graph-quotient enumeration. All subtractions in this definition are in ℤ. -/
def coeff (g : Graph) (i : Nat) : Int := fuel (g.order+1) g i

private theorem proper_congr {a b : Graph → Nat → Int}
    {g : Graph} (i : Nat)
    (sub : ∀ p ∈ flats g, ∀ j,
      a (quotient g p) j = b (quotient g p) j) :
    proper a g i = proper b g i := by
  simp only [proper]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [sub p hp]

private theorem step_congr {a b : Graph → Nat → Int} {g : Graph} (i : Nat)
    (sub : ∀ p ∈ flats g, ∀ j, a (quotient g p) j = b (quotient g p) j) :
    step a g i = step b g i := by
  simp only [step, proper_congr (g.order-1-i) sub, proper_congr i sub]

private theorem stable (s t : Nat) (g : Graph) (i : Nat)
    (hs : g.order < s) (ht : g.order < t) : fuel s g i = fuel t g i := by
  induction s generalizing t g i with
  | zero => omega
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      apply step_congr
      intro p hp j
      have lt := proper_order hp
      apply ih
      · change blockCount p < s
        omega
      · change blockCount p < t
        omega

private theorem coeff_step (g : Graph) (i : Nat) : coeff g i = step coeff g i := by
  change step (fuel g.order) g i = step coeff g i
  apply step_congr
  intro p hp j
  apply stable
  · exact proper_order hp
  · omega

theorem rank_zero (g : Graph) (h : g.order ≤ 1) (i : Nat) :
    coeff g i = if i=0 then 1 else 0 := by rw [coeff_step]; simp [step,h]

theorem high_degree (g : Graph) (h : 1 < g.order) (i : Nat) (hi : g.order-1 ≤ 2*i) :
    coeff g i = 0 := by
  rw [coeff_step]
  simp [step,Nat.not_le.mpr h,hi]

theorem low_degree (g : Graph) (h : 1 < g.order) (i : Nat) (hi : 2*i < g.order-1) :
    coeff g i = proper coeff g (g.order-1-i) - proper coeff g i := by
  rw [coeff_step]
  simp [step,Nat.not_le.mpr h,Nat.not_le.mpr hi]

/-- The degree cutoff and the integral subtraction force the Z symmetry,
    even before any identification with an abstract matroid. -/
theorem symmetry (g : Graph) (i : Nat) (hi : i ≤ g.order-1) :
    zCoeff coeff g i = zCoeff coeff g (g.order-1-i) := by
  let r := g.order-1
  have low (j : Nat) (hj : 2*j < r) :
      zCoeff coeff g j = zCoeff coeff g (r-j) := by
    have pos : 1 < g.order := by dsimp [r] at hj; omega
    have e := low_degree g pos j hj
    have z := high_degree g pos (r-j) (by change r ≤ 2*(r-j); omega)
    change coeff g j + proper coeff g j = coeff g (r-j) + proper coeff g (r-j)
    change coeff g j = proper coeff g (r-j) - proper coeff g j at e
    omega
  change zCoeff coeff g i = zCoeff coeff g (r-i)
  have ir : i ≤ r := hi
  by_cases small : 2*i < r
  · exact low i small
  by_cases middle : r-i = i
  · rw [middle]
  have e := low (r-i) (by omega)
  rw [show r-(r-i)=i by omega] at e
  exact e.symm

/-- Integral base, degree and Z-palindromicity laws on every graph in the
    contraction recursion. These do not assume nonnegativity. -/
structure Laws (root : Graph) (a : Graph → Nat → Int) : Prop where
  base : ∀ g, Palindromic.Below root g → g.order ≤ 1 → ∀ i, a g i = if i=0 then 1 else 0
  degree : ∀ g, Palindromic.Below root g → 1 < g.order → ∀ i, g.order-1 ≤ 2*i → a g i = 0
  palin : ∀ g, Palindromic.Below root g → ∀ i, i ≤ g.order-1 →
    zCoeff a g i = zCoeff a g (g.order-1-i)

theorem coeff_laws (root : Graph) : Laws root coeff :=
  ⟨fun g _ => rank_zero g, fun g _ => high_degree g, fun g _ => symmetry g⟩

private theorem step_of_laws {root g : Graph} {a : Graph → Nat → Int} (h : Laws root a)
    (hg : Palindromic.Below root g) (i : Nat) : step a g i = a g i := by
  unfold step
  by_cases tiny : g.order ≤ 1
  · rw [ite_eq_left tiny, h.base g hg tiny i]
  rw [ite_eq_right tiny]
  by_cases high : g.order-1 ≤ 2*i
  · rw [ite_eq_left high,h.degree g hg (by omega) i high]
  rw [ite_eq_right high]
  have s := h.palin g hg i (by omega)
  have z := h.degree g hg (by omega) (g.order-1-i) (by omega)
  unfold zCoeff at s
  omega

theorem unique {root : Graph} {a : Graph → Nat → Int} (h : Laws root a)
    (g : Graph) (hg : Palindromic.Below root g) (i : Nat) : coeff g i = a g i := by
  have aux (n : Nat) (u : Graph) (hu : Palindromic.Below root u) (hn : u.order<n)
      (j : Nat) : fuel n u j = a u j := by
    induction n generalizing u j with
    | zero => omega
    | succ n ih =>
      change step (fuel n) u j = a u j
      rw [← step_of_laws h hu j]
      apply step_congr
      intro p hp l
      apply ih _ (.contract hu hp)
      have lt := proper_order hp
      change blockCount p < n
      omega
  exact aux (g.order+1) g hg (by omega) i

private theorem cast_mass {α : Type} (xs : List α) (f : α → Nat) (v : α → Int)
    (same : ∀ x ∈ xs, (f x : Int) = v x) :
    ((xs.map f).sum : Int) = (xs.map v).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := same x (by simp)
    have tail := ih (fun y hy => same y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    rw [head,tail]

private theorem cast_sum (n : Nat) (g : Graph) (i : Nat)
    (same : ∀ p ∈ flats g, ∀ j, (coeffFuel n (quotient g p) j : Int) = coeff (quotient g p) j) :
    (properZ n g i : Int) = proper coeff g i := by
  rw [proper_eq]
  apply cast_mass
  intro p hp
  by_cases d : g.order-blockCount p ≤ i <;> simp [term, d, same p hp]

/-- Signed nonnegativity at all descendants suffices to justify every
    truncated subtraction during the evaluation of klCoeff. -/
theorem cast_klCoeff {root : Graph}
    (positive : ∀ g, Palindromic.Below root g → ∀ i, 0 ≤ coeff g i)
    (g : Graph) (hg : Palindromic.Below root g) (i : Nat) : (klCoeff g i : Int) = coeff g i := by
  have aux (n : Nat) (u : Graph) (hu : Palindromic.Below root u) (hn : u.order<n)
      (j : Nat) : (coeffFuel n u j : Int) = coeff u j := by
    induction n generalizing u j with
    | zero => omega
    | succ n ih =>
      rw [PartitionSums.fuel_step]
      by_cases small : u.order ≤ 1
      · rw [ite_eq_left small,rank_zero u small j]
        by_cases zero : j=0 <;> simp [zero]
      rw [ite_eq_right small]
      by_cases high : u.order-1 ≤ 2*j
      · rw [ite_eq_left high,high_degree u (by omega) j high] <;> rfl
      rw [ite_eq_right high]
      have same (p : List Nat) (hp : p ∈ flats u) (l : Nat) :
          (coeffFuel n (quotient u p) l : Int) = coeff (quotient u p) l := by
        apply ih _ (.contract hu hp)
        have lt := proper_order hp
        change blockCount p < n
        omega
      have hi := cast_sum n u (u.order-1-j) same
      have lo := cast_sum n u j same
      have signed := low_degree u (by omega) j (by omega)
      have nonnegative := positive u hu j
      omega
  exact aux (g.order+1) g hg (by omega) i

theorem all_casts_iff_nonnegative (root : Graph) :
    (∀ g, Palindromic.Below root g → ∀ i, (klCoeff g i : Int) = coeff g i) ↔
      (∀ g, Palindromic.Below root g → ∀ i, 0 ≤ coeff g i) := by
  constructor
  · intro h g hg i
    rw [← h g hg i]
    exact Int.natCast_nonneg _
  · exact fun h => cast_klCoeff h

/-- Transfer to an independently supplied integer coefficient family. The
    comparison needs its signed KL laws and positivity on all descendants. -/
theorem witness_cast_of_laws {a : Graph → Nat → Int} (h : Laws witness a)
    (positive : ∀ g, Palindromic.Below witness g → ∀ i, 0 ≤ a g i) (i : Nat) :
    (klCoeff witness i : Int) = a witness i := by
  have hpos (g : Graph) (hg : Palindromic.Below witness g) (j : Nat) : 0 ≤ coeff g j := by
    rw [unique h g hg j]
    exact positive g hg j
  exact (cast_klCoeff hpos witness .top i).trans (unique h witness .top i)

theorem witness_gap_of_laws {a : Graph → Nat → Int} (h : Laws witness a)
    (positive : ∀ g, Palindromic.Below witness g → ∀ i, 0 ≤ a g i) :
    (2:Int)^78*(a witness 3*a witness 3) < a witness 2*a witness 4 := by
  rw [← witness_cast_of_laws h positive 3,← witness_cast_of_laws h positive 2,
    ← witness_cast_of_laws h positive 4]
  have H := Int.ofNat_lt.mpr CompletedBounds.coefficient_gap
  have castFactor : ((2^78 : Nat) : Int) = (2 : Int)^78 := by decide
  simpa only [Int.natCast_mul,castFactor] using H

end GraphicKL.SignedKL
