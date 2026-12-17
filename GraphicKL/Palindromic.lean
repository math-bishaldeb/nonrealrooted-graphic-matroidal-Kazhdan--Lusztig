import GraphicKL.PartitionSums

namespace GraphicKL.Palindromic
open PartitionSums FlatSupport

-- Restrict the comparison to graphs actually reached in the recurrence.
inductive Below (root : Graph) : Graph → Prop where
  | top : Below root root
  | contract {g : Graph} {p : List Nat} :
      Below root g → p ∈ flats g → Below root (quotient g p)

def sumAt (a : Graph → Nat → Nat) (g : Graph) (j : Nat) :=
  mass (fun p =>
    let d := g.order-blockCount p
    if d ≤ j then a (quotient g p) (j-d) else 0) (flats g)

def zCoeff (a : Graph → Nat → Nat) (g : Graph) (j : Nat) :=
  a g j + sumAt a g j

/-- Positive-coefficient KL characterization on the connected-flat quotients
    of one graph. The symmetry includes the coefficient of the least flat. -/
structure Laws (root : Graph) (a : Graph → Nat → Nat) : Prop where
  rankZero : ∀ g, Below root g → g.order ≤ 1 → ∀ i, a g i = if i=0 then 1 else 0
  degree : ∀ g, Below root g → 1 < g.order → ∀ i, g.order-1 ≤ 2*i → a g i = 0
  symmetry : ∀ g, Below root g → ∀ i, i ≤ g.order-1 →
    zCoeff a g i = zCoeff a g (g.order-1-i)

private theorem sum_eq (fuel : Nat) (a : Graph → Nat → Nat) (g : Graph) (j : Nat)
    (same : ∀ p ∈ flats g, ∀ i, coeffFuel fuel (quotient g p) i = a (quotient g p) i) :
    properZ fuel g j = sumAt a g j := by
  rw [proper_eq]
  apply mass_congr
  intro p hp
  simp [term,same p hp]

theorem agree {root : Graph} {a : Graph → Nat → Nat} (h : Laws root a)
    (fuel : Nat) (g : Graph) (hg : Below root g) (hf : g.order < fuel) (i : Nat) :
    coeffFuel fuel g i = a g i := by
  induction fuel generalizing g i with
  | zero => omega
  | succ fuel ih =>
    rw [fuel_step]
    by_cases small : g.order ≤ 1
    · rw [ite_eq_left small]
      exact (h.rankZero g hg small i).symm
    rw [ite_eq_right small]
    by_cases high : g.order-1 ≤ 2*i
    · rw [ite_eq_left high,h.degree g hg (by omega) i high]
    rw [ite_eq_right high]
    have equal (j : Nat) := sum_eq fuel a g j (by
      intro p hp u
      have k := proper_order hp
      exact ih (quotient g p) (.contract hg hp) (by change blockCount p < fuel <;> omega) u)
    rw [equal,equal]
    have sym := h.symmetry g hg i (by omega)
    have zero := h.degree g hg (by omega) (g.order-1-i) (by omega)
    unfold zCoeff at sym
    omega

theorem witness_eq {a : Graph → Nat → Nat} (h : Laws witness a) (i : Nat) :
    klCoeff witness i = a witness i :=
  agree h _ witness .top (by omega) i

/-- The global fuel in a mirrored flat sum can be replaced with a fresh
    quotient-local fuel as soon as both exceed the quotient order. -/
theorem fuel_irrel (f f' : Nat) (g : Graph) (i : Nat) (hf : g.order < f)
    (hf' : g.order < f') : coeffFuel f g i = coeffFuel f' g i := by
  induction f generalizing f' g i with
  | zero => omega
  | succ f ih =>
    cases f' with
    | zero => omega
    | succ other =>
      have same (j : Nat) : properZ f g j = properZ other g j := by
        rw [proper_eq,proper_eq]
        apply mass_congr
        intro p hp
        have lt := proper_order hp
        unfold term
        split
        · apply ih
          · change blockCount p < f <;> omega
          · change blockCount p < other <;> omega
        · rfl
      simp only [fuel_step,same]

end GraphicKL.Palindromic
