import GraphicKL.UpperFlatMap

namespace GraphicKL.LatticePolynomial

/-- Finite enumeration of potential strict successors, an order test, and
    absolute ranks. Intervals in the recursion always live on the same
    ground type. The least point can be supplied separately. -/
structure Ranked (α : Type) where
  entries : List α
  below : α → α → Prop
  rank : α → Nat
  topRank : Nat

noncomputable section
open Classical

def above {α : Type} (L : Ranked α) (x : α) :=
  L.entries.filter (fun y => if L.below x y ∧ L.rank x < L.rank y then true else false)

private theorem test_true (P : Prop) [Decidable P] :
    (if P then true else false) = true ↔ P := by
  by_cases h : P <;> simp [h]

theorem mem_above {α : Type} (L : Ranked α) (x y : α) :
    y ∈ above L x ↔ y ∈ L.entries ∧ L.below x y ∧ L.rank x < L.rank y := by
  simp only [above, List.mem_filter, test_true]

def corank {α : Type} (L : Ranked α) (x : α) := L.topRank - L.rank x

def proper {α : Type} (L : Ranked α) (a : α → Nat → Int) (x : α) (i : Nat) : Int :=
  ((above L x).map fun y => let d := L.rank y - L.rank x
    if d ≤ i then a y (i-d) else 0).sum

private def step {α : Type} (L : Ranked α) (a : α → Nat → Int) (x : α) (i : Nat) : Int :=
  if corank L x=0 then (if i=0 then 1 else 0)
  else if corank L x ≤ 2*i then 0
  else proper L a x (corank L x-i) - proper L a x i

def fuel {α : Type} (L : Ranked α) : Nat → α → Nat → Int
  | 0,_,_ => 0
  | n+1,x,i => step L (fuel L n) x i

def coeff {α : Type} (L : Ranked α) (x : α) (i : Nat) :=
  fuel L (corank L x+1) x i

def zCoeff {α : Type} (L : Ranked α) (x : α) (i : Nat) :=
  coeff L x i + proper L (coeff L) x i

private theorem sum_congr_on {α : Type} (xs : List α) (f h : α → Int)
    (same : ∀ x ∈ xs, f x = h x) :
    (xs.map f).sum = (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := same x (by simp)
    have tail := ih (fun y hy => same y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, head, tail]

private theorem proper_congr {α : Type} (L : Ranked α) (x : α)
    {a b : α → Nat → Int} (eq : ∀ y ∈ above L x, ∀ i, a y i=b y i) (j : Nat) :
    proper L a x j = proper L b x j := by
  simp only [proper]
  apply sum_congr_on
  intro y hy
  simp [eq y hy]

private theorem step_congr {α : Type} (L : Ranked α) (x : α)
    {a b : α → Nat → Int} (eq : ∀ y ∈ above L x, ∀ i, a y i=b y i) (j : Nat) :
    step L a x j = step L b x j := by
  simp only [step,proper_congr L x eq]

private theorem smaller {α : Type} {L : Ranked α} {x y : α} (hy : y ∈ above L x)
    (positive : 0 < corank L x) : corank L y < corank L x := by
  have h := ((mem_above L x y).mp hy).2.2
  change 0 < L.topRank - L.rank x at positive
  change L.topRank - L.rank y < L.topRank - L.rank x
  grind

private theorem stable {α : Type} (L : Ranked α) (s t : Nat) (x : α) (i : Nat)
    (hs : corank L x<s) (ht : corank L x<t) : fuel L s x i = fuel L t x i := by
  induction s generalizing t x i with
  | zero => exact False.elim (Nat.not_lt_zero _ hs)
  | succ s ih =>
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ ht)
    | succ t =>
      by_cases z : corank L x=0
      · simp [fuel,step,z]
      · apply step_congr
        intro y hy j
        have h := smaller hy (Nat.pos_of_ne_zero z)
        exact ih t y j
          (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hs))
          (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ ht))

theorem coeff_step {α : Type} (L : Ranked α) (x : α) (i : Nat) :
    coeff L x i = step L (coeff L) x i := by
  change step L (fuel L (corank L x)) x i = _
  by_cases z : corank L x=0
  · simp [step,z]
  · apply step_congr
    intro y hy j
    exact stable L (corank L x) (corank L y+1) y j
      (smaller hy (Nat.pos_of_ne_zero z)) (Nat.lt_succ_self _)

theorem rank_zero {α : Type} (L : Ranked α) (x : α) (zero : corank L x=0) (i : Nat) :
    coeff L x i = if i=0 then 1 else 0 := by rw [coeff_step]; simp [step,zero]

theorem high_degree {α : Type} (L : Ranked α) (x : α) (i : Nat)
    (pos : 0<corank L x) (hi : corank L x≤2*i) : coeff L x i=0 := by
  have nz : corank L x ≠ 0 := by grind
  rw [coeff_step, step, ite_eq_right nz, ite_eq_left hi]

theorem low_degree {α : Type} (L : Ranked α) (x : α) (i : Nat)
    (lo : 2*i<corank L x) :
    coeff L x i = proper L (coeff L) x (corank L x-i) - proper L (coeff L) x i := by
  have nz : corank L x ≠ 0 := by grind
  rw [coeff_step, step, ite_eq_right nz, ite_eq_right (Nat.not_le.mpr lo)]

theorem symmetry {α : Type} (L : Ranked α) (x : α) (i : Nat) (hi : i≤corank L x)
    (_bounded : ∀ y ∈ L.entries, L.rank y ≤ L.topRank) :
    zCoeff L x i = zCoeff L x (corank L x-i) := by
  let r := corank L x
  have low (j : Nat) (hj : 2*j<r) : zCoeff L x j = zCoeff L x (r-j) := by
    have eq := low_degree L x j hj
    have high := high_degree L x (r-j) (by change 0<r; grind) (by change r≤2*(r-j); grind)
    change coeff L x j = proper L (coeff L) x (r-j) - proper L (coeff L) x j at eq
    change coeff L x j + proper L (coeff L) x j =
      coeff L x (r-j) + proper L (coeff L) x (r-j)
    rw [eq, high, Int.sub_add_cancel, Int.zero_add]
  change zCoeff L x i=zCoeff L x (r-i)
  change i≤r at hi
  by_cases h : 2*i<r
  · exact low i h
  by_cases m : r-i=i
  · rw [m]
  · have eq := low (r-i) (by grind)
    rw [show r-(r-i)=i by grind] at eq
    exact eq.symm

private theorem sum_perm {α : Type} (w : α → Int) {xs ys : List α}
    (p : xs.Perm ys) : (xs.map w).sum=(ys.map w).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A rank-preserving interval isomorphism supplies a permutation of the
    strict successors at each point and preserves all their rank differences.
    Enumeration order and the names of the underlying flats are immaterial. -/
theorem invariant {α β : Type} (A : Ranked α) (B : Ranked β) (f : α → β)
    (scope : α → Prop) (closed : ∀ x, scope x → ∀ y ∈ above A x, scope y)
    (heights : ∀ x, scope x → corank A x = corank B (f x))
    (indices : ∀ x, scope x → ∀ y ∈ above A x, A.rank y-A.rank x=B.rank (f y)-B.rank (f x))
    (perm : ∀ x, scope x → ((above A x).map f).Perm (above B (f x)))
    (x : α) (hx : scope x) (i : Nat) : coeff A x i = coeff B (f x) i := by
  have sameFuel (n : Nat) (u : α) (hu : scope u) (j : Nat) :
      fuel A n u j = fuel B n (f u) j := by
    induction n generalizing u j with
    | zero => rfl
    | succ n ih =>
      have eqSum (d : Nat) : proper A (fuel A n) u d = proper B (fuel B n) (f u) d := by
        let weight := fun v => if B.rank v-B.rank (f u) ≤ d then
          fuel B n v (d-(B.rank v-B.rank (f u))) else 0
        have transport := sum_perm weight (perm u hu)
        change proper A (fuel A n) u d = ((above B (f u)).map weight).sum
        rw [← transport, List.map_map, proper]
        apply sum_congr_on
        intro v hv
        have child := ih v (closed u hu v hv)
        simp only [Function.comp_apply, weight, indices u hu v hv, child]
      change step A (fuel A n) u j = step B (fuel B n) (f u) j
      simp only [step,heights u hu,eqSum]
  change fuel A (corank A x+1) x i = fuel B (corank B (f x)+1) (f x) i
  rw [← heights x hx]
  exact sameFuel _ x hx i

open GraphicFlats FlatConnectivity GraphicContraction EdgeFlatPolynomial UpperFlatMap

/-- Positive edge flats are obtained by testing closure on the entire
    powerset of the original graph. Every interval in this Ranked structure
    compares the original edge predicates by inclusion. -/
def edgeLattice (g : Graph) : Ranked EdgeSet where
  entries := positiveFlats g
  below := Included
  rank := edgeRank g
  topRank := edgeRank g (Ground g)

/-- The strict-successor list uses the same order and filter as the
    corresponding upper interval of positive graphic flats. -/
private theorem above_edge (g : Graph) (U : EdgeSet) :
    above (edgeLattice g) U = posAbove g U := by
  rfl

def empty : EdgeSet := fun _ _ => False

private theorem discrete (n : Nat) :
    List.range n ∈ partitions n ∧ blockCount (List.range n) = n := by
  induction n with
  | zero => simp [partitions, blockCount]
  | succ n ih =>
    rw [List.range_succ]
    constructor
    · change _ ∈ (partitions n).flatMap PartitionSums.next
      refine List.mem_flatMap.mpr ⟨List.range n,ih.1,List.mem_map.mpr ⟨n,?_,rfl⟩⟩
      exact List.mem_range.mpr (by rw [ih.2] <;> exact Nat.lt_succ_self n)
    · rw [PartitionSums.count_append, ih.2, Nat.max_eq_right (Nat.le_succ n)]

private theorem trivial_reach {u v : Nat} : Reach empty u v ↔ u=v := by
  constructor
  · intro w
    induction w with
    | refl => rfl
    | step _ e _ => exact False.elim (e.elim id id)
  · rintro rfl
    exact .refl

theorem empty_rank (g : Graph) : edgeRank g empty = 0 := by
  have eq : List.range g.order = components g empty := by
    apply components_unique
    refine ⟨(discrete _).1,?_⟩
    intro u hu v hv
    simp [hu,hv,trivial_reach]
  rw [edgeRank,← eq,(discrete _).2,Nat.sub_self]

theorem empty_closed {g : Graph} (c : Vertices.SimpleConnected g) : Closed g empty := by
  intro u v
  constructor
  · exact False.elim
  · rintro ⟨e,w⟩
    have uv := trivial_reach.mp w
    subst v
    have loop := c.1 u e.1
    have edge := e.2.2
    simp [loop] at edge

private theorem above_empty (g : Graph) :
    above (edgeLattice g) empty = positiveFlats g := by
  rw [above_edge, posAbove]
  apply List.filter_eq_self.mpr
  intro F h
  have pos := ((flat_membership _ _).mp h).2
  have full : Included empty F := fun _ _ => False.elim
  have ht : Included empty F ∧ edgeRank g empty < edgeRank g F :=
    ⟨full, by rw [empty_rank]; exact pos⟩
  exact (test_true _).mpr ht

private theorem nonempty_components {g : Graph} (c : Vertices.SimpleConnected g) (F : EdgeSet) :
    0 < blockCount (components g F) := by
  obtain ⟨r,hr,_⟩ := c.2.2
  let p := components g F
  have pc := (components_spec g F).1
  have len := (PartitionSums.valid _ _ pc).1
  have bound : r < p.length := by
    change r < (components g F).length
    rw [len]
    exact hr
  have mem : p[r] ∈ p := List.getElem_mem ..
  have lt : p[r] < blockCount p :=
    (ComposeFlats.count_le p (blockCount p)).mp (Nat.le_refl _) _ mem
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt

theorem edge_rank_bounded {g : Graph} (c : Vertices.SimpleConnected g) (F : EdgeSet) :
    (edgeLattice g).rank F ≤ (edgeLattice g).topRank := by
  change g.order-blockCount (components g F) ≤ edgeRank g (Ground g)
  rw [ground_rank c]
  have pos := nonempty_components c F
  grind

private theorem corank_minor {g : Graph} (c : Vertices.SimpleConnected g) (X : EdgeSet) :
    corank (edgeLattice g) X = (minor g X).order-1 := by
  change edgeRank g (Ground g) - (g.order - blockCount (components g X)) =
    blockCount (components g X)-1
  rw [ground_rank c]
  have le := (PartitionSums.valid _ _ (components_spec g X).1).2.1
  have pos := nonempty_components c X
  grind

/-- The fixed-ground interval above X gives the same polynomial as the
    bottom interval in the simplification of the contracted graph. -/
theorem contraction_invariance {g : Graph} (c : Vertices.SimpleConnected g)
    (s : Symmetric g) {X : EdgeSet} (xClosed : Closed g X) (i : Nat) :
    coeff (edgeLattice g) X i = coeff (edgeLattice (minor g X)) empty i := by
  let M := minor g X
  let P := fun U => Closed g U ∧ Included X U
  have con : Vertices.SimpleConnected M := quotient_connected (components_spec g X).1 c
  have keep (U : EdgeSet) (hu : P U) (V : EdgeSet) (h : V ∈ above (edgeLattice g) U) : P V := by
    rw [above_edge] at h
    obtain ⟨cl,inc,_⟩ := (mem_posAbove g U V).mp h
    exact ⟨cl,fun a b e => inc a b (hu.2 a b e)⟩
  have heights (U : EdgeSet) (hu : P U) :
      corank (edgeLattice g) U = corank (edgeLattice M) (down g X U) := by
    have sum := rank_sum s xClosed hu.1 hu.2
    have top := corank_minor c X
    change edgeRank g (Ground g) - edgeRank g X = M.order-1 at top
    change edgeRank g (Ground g) - edgeRank g U = edgeRank M (Ground M) - edgeRank M (down g X U)
    rw [ground_rank con]
    change edgeRank g X + edgeRank M (down g X U) = edgeRank g U at sum
    rw [← sum, ← top]
    grind
  have idx (U : EdgeSet) (hu : P U) (V : EdgeSet) (hv : V ∈ above (edgeLattice g) U) :
      (edgeLattice g).rank V - (edgeLattice g).rank U =
      (edgeLattice M).rank (down g X V) - (edgeLattice M).rank (down g X U) := by
    have gv := keep U hu V hv
    have u := rank_sum s xClosed hu.1 hu.2
    have v := rank_sum s xClosed gv.1 gv.2
    change edgeRank g V-edgeRank g U =
      edgeRank (minor g X) (down g X V) - edgeRank (minor g X) (down g X U)
    rw [← v, ← u]
    grind
  have transport (U : EdgeSet) (hu : P U) :
      ((above (edgeLattice g) U).map (down g X)).Perm
        (above (edgeLattice M) (down g X U)) := by
    rw [above_edge, above_edge]
    exact down_perm_above s xClosed hu.1 hu.2
  have h := invariant (edgeLattice g) (edgeLattice M) (down g X) P keep heights idx
    transport X ⟨xClosed,fun _ _ e => e⟩ i
  rw [down_self s xClosed] at h
  exact h

private theorem root_signed (n : Nat) (g : Graph) (bound : g.order ≤ n)
    (c : Vertices.SimpleConnected g) (s : Symmetric g) (i : Nat) :
    coeff (edgeLattice g) empty i = SignedKL.coeff g i := by
  induction n generalizing g i with
  | zero =>
    obtain ⟨r,hr,_⟩ := c.2.2
    exact False.elim (Nat.not_lt_zero r (Nat.lt_of_lt_of_le hr bound))
  | succ n ih =>
    have r : corank (edgeLattice g) empty = g.order-1 := by
      change edgeRank g (Ground g) - edgeRank g empty = _
      rw [ground_rank c,empty_rank,Nat.sub_zero]
    by_cases tiny : g.order ≤ 1
    · have zero : corank (edgeLattice g) empty = 0 :=
        r.trans (Nat.sub_eq_zero_of_le tiny)
      rw [rank_zero _ _ zero i, SignedKL.rank_zero g tiny i]
    have rank : 1 < g.order := Nat.lt_of_not_ge tiny
    by_cases hi : g.order-1 ≤ 2*i
    · have pos : 0 < corank (edgeLattice g) empty := by rw [r]; grind
      have cut : corank (edgeLattice g) empty ≤ 2*i := by rw [r]; exact hi
      rw [high_degree _ _ i pos cut, SignedKL.high_degree g rank i hi]
    have low : 2*i < g.order-1 := Nat.lt_of_not_ge hi
    have below : 2*i < corank (edgeLattice g) empty := by rw [r]; exact low
    rw [low_degree _ _ i below, SignedKL.low_degree g rank i low, r]
    have agree (d : Nat) :
        proper (edgeLattice g) (coeff (edgeLattice g)) empty d =
        SignedKL.proper SignedKL.coeff g d := by
      rw [← sum_agrees SignedKL.coeff g s d]
      rw [proper, flatSum, above_empty]
      apply sum_congr_on
      intro F hf
      obtain ⟨cl,pos⟩ := (flat_membership g F).mp hf
      change (if edgeRank g F-edgeRank g empty ≤ d then
        coeff (edgeLattice g) F (d-(edgeRank g F-edgeRank g empty)) else 0) = _
      rw [empty_rank,Nat.sub_zero]
      by_cases inRange : edgeRank g F ≤ d
      · simp only [ite_eq_left inRange]
        rw [contraction_invariance c s cl]
        have smallerOrder : (minor g F).order ≤ n := by
          change blockCount (components g F) ≤ n
          change 0 < g.order-blockCount (components g F) at pos
          grind
        exact ih (minor g F) smallerOrder
          (quotient_connected (components_spec g F).1 c)
          (quotient_symmetric s (components g F)) (d-edgeRank g F)
      · simp only [ite_eq_right inRange]
    rw [agree,agree]

theorem edge_polynomial_agrees {g : Graph} (connected : Vertices.SimpleConnected g)
    (s : Symmetric g) (i : Nat) :
    coeff (edgeLattice g) empty i = EdgeFlatPolynomial.coeff g i :=
  (root_signed g.order g (Nat.le_refl _) connected s i).trans
    (signed_agrees connected s g .top i).symm

theorem witness_agrees (i : Nat) :
    coeff (edgeLattice witness) empty i = EdgeFlatPolynomial.coeff witness i :=
  edge_polynomial_agrees Vertices.witness_simple_connected witness_symmetric i

end
end GraphicKL.LatticePolynomial
