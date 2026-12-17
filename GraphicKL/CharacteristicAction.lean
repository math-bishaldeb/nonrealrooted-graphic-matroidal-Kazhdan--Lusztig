import GraphicKL.SignedKL

namespace GraphicKL.CharacteristicAction
open FlatSupport

abbrev Family := Graph → Nat → Int

def rank (g : Graph) := g.order-1

/-- Reversal in the specified matroid rank, including the zero extension
    beyond that rank. -/
def bar (a : Family) (g : Graph) (i : Nat) : Int :=
  if i ≤ rank g then a g (rank g-i) else 0

private def properUnshifted (a : Family) (g : Graph) (i : Nat) : Int :=
  ((flats g).map (fun p => a (quotient g p) i)).sum

/-- Action of the unweighted zeta function on coefficient families. -/
def zeta (a : Family) (g : Graph) (i : Nat) : Int :=
  a g i + properUnshifted a g i

/-- The reversed zeta function has the monomial t^(rank F) on [0,F]. -/
abbrev reversedZeta (a : Family) := SignedKL.zCoeff a

private theorem quotient_rank {g : Graph} {p : List Nat} (hp : p ∈ flats g) :
    rank (quotient g p) + (g.order-blockCount p) = rank g := by
  have lt := proper_order hp
  have pc := (List.mem_filter.mp hp).1
  have plen := (PartitionSums.valid _ p pc).1
  have zero : 0 < blockCount p := by
    cases p with
    | nil =>
      have orderZero : g.order = 0 := plen.symm
      have bad : blockCount ([] : List Nat) < 0 := by
        simpa only [orderZero] using lt
      exact False.elim (Nat.not_lt_zero _ bad)
    | cons a as =>
      have member : a ∈ a :: as := by simp
      have bound : a < blockCount (a :: as) :=
        (ComposeFlats.count_le (a :: as) (blockCount (a :: as))).mp
          (Nat.le_refl _) a member
      exact Nat.lt_of_le_of_lt (Nat.zero_le a) bound
  change (blockCount p-1)+(g.order-blockCount p) = g.order-1
  omega

private theorem sum_eq {α : Type} (xs : List α) (f h : α → Int)
    (same : ∀ x ∈ xs, f x = h x) : (xs.map f).sum = (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := same x (by simp)
    have tail := ih (fun y hy => same y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, head, tail]

private theorem sum_zero {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,h a (by simp),Int.zero_add]
    exact ih (fun x hx => h x (by simp [hx]))

theorem zeta_bar (a : Family) (g : Graph) (i : Nat) :
    zeta (bar a) g i = bar (reversedZeta a) g i := by
  by_cases hi : i ≤ rank g
  · unfold zeta
    rw [bar,ite_eq_left hi,bar,ite_eq_left hi]
    change _ + properUnshifted _ _ _ = _ + SignedKL.proper a g (rank g-i)
    apply congrArg (a g (rank g-i) + ·)
    apply sum_eq
    intro p hp
    have shift := quotient_rank hp
    by_cases inRank : i ≤ rank (quotient g p)
    · have shifted : g.order-blockCount p ≤ rank g-i := by omega
      have degree : rank (quotient g p)-i = rank g-i-(g.order-blockCount p) := by omega
      simp [bar,inRank,shifted,degree]
    · have shifted : ¬g.order-blockCount p ≤ rank g-i := by omega
      simp [bar,inRank,shifted]
  · unfold zeta
    rw [bar,ite_eq_right hi,bar,ite_eq_right hi,Int.zero_add]
    apply sum_zero
    intro p hp
    have shift := quotient_rank hp
    simp [bar,show ¬i ≤ rank (quotient g p) by omega]

/-- Mobius inversion by strict flat descent. Each unfolding is one
    inclusion-exclusion step in the interval above the current flat. -/
private def invertFuel (a : Family) : Nat → Graph → Nat → Int
  | 0, _, _ => 0
  | n+1, g, i => a g i - properUnshifted (invertFuel a n) g i

def mobius (a : Family) (g : Graph) (i : Nat) : Int :=
  invertFuel a (g.order+1) g i

private theorem proper_congr {a b : Family} {g : Graph} (i : Nat)
    (same : ∀ p ∈ flats g, a (quotient g p) i = b (quotient g p) i) :
    properUnshifted a g i = properUnshifted b g i := sum_eq _ _ _ same

private theorem stable (a : Family) (s t : Nat) (g : Graph) (i : Nat)
    (hs : g.order<s) (ht : g.order<t) : invertFuel a s g i = invertFuel a t g i := by
  induction s generalizing t g with
  | zero => omega
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      change a g i - properUnshifted _ g i = a g i - properUnshifted _ g i
      apply congrArg (a g i - ·)
      apply proper_congr
      intro p hp
      have lt := proper_order hp
      exact ih t (quotient g p) (by change blockCount p<s; omega) (by change blockCount p<t; omega)

theorem mobius_step (a : Family) (g : Graph) (i : Nat) :
    mobius a g i = a g i - properUnshifted (mobius a) g i := by
  change a g i - properUnshifted _ g i = _
  apply congrArg (a g i - ·)
  apply proper_congr
  intro p hp
  apply stable
  · exact proper_order hp
  · omega

theorem zeta_mobius (a : Family) : zeta (mobius a) = a := by
  funext g i
  unfold zeta
  rw [mobius_step a g i]
  omega

theorem mobius_zeta (a : Family) : mobius (zeta a) = a := by
  have aux (n : Nat) (g : Graph) (i : Nat) (hg : g.order<n) :
      invertFuel (zeta a) n g i = a g i := by
    induction n generalizing g with
    | zero => omega
    | succ n ih =>
      change (a g i + properUnshifted a g i) - properUnshifted _ g i = _
      have eq : properUnshifted (invertFuel (zeta a) n) g i = properUnshifted a g i := by
        apply proper_congr
        intro p hp
        have lt := proper_order hp
        exact ih (quotient g p) (by change blockCount p < n; omega)
      rw [eq]
      omega
  funext g i
  exact aux _ _ _ (by omega)

/-- Incidence-algebra action of the characteristic kernel χ = μ * bar ζ. -/
def characteristic (a : Family) := mobius (reversedZeta a)

theorem characteristic_identity_iff (a : Family) :
    bar a = characteristic a ↔ bar (reversedZeta a) = reversedZeta a := by
  have commute : zeta (bar a) = bar (reversedZeta a) := funext fun g =>
    funext fun i => zeta_bar a g i
  constructor
  · intro h
    rw [← commute,h]
    exact zeta_mobius _
  · intro h
    have x := congrArg mobius (commute.trans h)
    rw [mobius_zeta] at x
    exact x

private theorem above (g : Graph) (i : Nat) (hi : rank g < i) :
    SignedKL.coeff g i = 0 := by
  by_cases h : g.order≤1
  · rw [SignedKL.rank_zero _ h]
    simp [show i≠0 by omega]
  · exact SignedKL.high_degree _ (by omega) _ (by change rank g ≤ 2*i; omega)

theorem z_above (g : Graph) (i : Nat) (hi : rank g < i) :
    reversedZeta SignedKL.coeff g i = 0 := by
  have z : SignedKL.proper SignedKL.coeff g i = 0 := by
    apply sum_zero
    intro p hp
    have shift := quotient_rank hp
    have d : g.order-blockCount p ≤ i := by omega
    have e := above (quotient g p) (i-(g.order-blockCount p)) (by omega)
    simp [d,e]
  change SignedKL.coeff g i + SignedKL.proper SignedKL.coeff g i = 0
  rw [above _ _ hi,z] <;> rfl

theorem signed_characteristic : bar SignedKL.coeff = characteristic SignedKL.coeff := by
  apply (characteristic_identity_iff _).mpr
  funext g i
  by_cases h : i ≤ rank g
  · rw [bar,ite_eq_left h]
    exact (SignedKL.symmetry g i h).symm
  · rw [bar,ite_eq_right h]
    exact (z_above g i (by omega)).symm

/-- Uniqueness stated directly with the characteristic kernel. The input
    polynomial family may be defined independently of the Z-polynomial. -/
theorem unique_of_characteristic (a : Family)
    (base : ∀ g, g.order ≤ 1 → ∀ i, a g i = if i=0 then 1 else 0)
    (degree : ∀ g, 1 < g.order → ∀ i, rank g ≤ 2*i → a g i = 0)
    (epw : bar a = characteristic a) (g : Graph) (i : Nat) :
    SignedKL.coeff g i = a g i := by
  have eq := (characteristic_identity_iff a).mp epw
  apply SignedKL.unique (root := g) _ g .top i
  constructor
  · exact fun u _ => base u
  · exact fun u _ => degree u
  · intro u _ j hj
    have point := congrFun (congrFun eq u) j
    have h : j ≤ rank u := hj
    change
      (if j ≤ rank u then SignedKL.zCoeff a u (rank u - j) else 0) =
        SignedKL.zCoeff a u j at point
    rw [ite_eq_left h] at point
    exact point.symm

/-- The ordinary connected-graph instance only needs the characteristic
    recurrence on contraction descendants, all of which are connected. -/
theorem unique_on_descendants {root : Graph} (a : Family)
    (base : ∀ g, Palindromic.Below root g → g.order ≤ 1 → ∀ i, a g i = if i=0 then 1 else 0)
    (degree : ∀ g, Palindromic.Below root g → 1 < g.order →
      ∀ i, rank g ≤ 2*i → a g i = 0)
    (epw : ∀ g, Palindromic.Below root g → ∀ i, bar a g i = characteristic a g i)
    (g : Graph) (hg : Palindromic.Below root g) (i : Nat) :
    SignedKL.coeff g i = a g i := by
  apply SignedKL.unique _ g hg i
  refine ⟨base,degree,?_⟩
  intro u hu j hj
  have sub : properUnshifted (bar a) u j = properUnshifted (characteristic a) u j :=
    proper_congr j (fun p hp => epw _ (.contract hu hp) j)
  have equal : zeta (bar a) u j = zeta (characteristic a) u j := by
    unfold zeta
    rw [epw u hu j,sub]
  rw [zeta_bar,show zeta (characteristic a) = reversedZeta a from zeta_mobius _] at equal
  have h : j ≤ rank u := hj
  change
    (if j ≤ rank u then SignedKL.zCoeff a u (rank u - j) else 0) =
      SignedKL.zCoeff a u j at equal
  rw [ite_eq_left h] at equal
  exact equal.symm

end GraphicKL.CharacteristicAction
