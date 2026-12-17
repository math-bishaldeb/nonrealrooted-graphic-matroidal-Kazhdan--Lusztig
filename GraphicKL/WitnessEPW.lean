import GraphicKL.OrderedPolynomial
import GraphicKL.LatticeCharacteristic
import GraphicKL.GraphicRank

namespace GraphicKL.WitnessEPW
open CycleMatroid GraphicRank OrderedFlatBridge LatticeCharacteristic LatticePolynomial
noncomputable section
open Classical

/-- Rank monotonicity derived from maximum forest size on the actual ground type. -/
theorem rank_mono {g : Graph} {S T : EdgeSubset g} (inc : ∀ e, S e → T e) :
    orderedRank S ≤ orderedRank T := by
  obtain ⟨es,f,sub,len⟩ := (rank_is_maximum S).1
  have le := (rank_is_maximum T).2 es f (fun e he => inc e (sub e he))
  rw [len] at le
  exact le

/-- Distinct nested closed sets have strictly increasing rank. An edge in
    the larger set outside the smaller flat increases the rank by one. -/
theorem strict_rank {g : Graph} {S T : EdgeSubset g} (flat : IsFlat S)
    (inc : ∀ e, S e → T e) (ne : S ≠ T) : orderedRank S < orderedRank T := by
  have outside : ∃ e, T e ∧ ¬S e := by
    apply Classical.byContradiction
    intro missing
    apply ne
    funext e
    apply propext
    refine ⟨inc e,?_⟩
    intro te
    exact Classical.byContradiction (fun se => missing ⟨e,te,se⟩)
  obtain ⟨e,te,se⟩ := outside
  have fresh : ¬close S e := fun dep => se ((flat e).mpr dep)
  have rankEq := rank_increment S e fresh
  have le := rank_mono (S := addEdge S e) (T := T) (by
    intro v hv
    rcases hv with sv|eq
    · exact inc v sv
    · subst v
      exact te)
  rw [rankEq] at le
  exact Nat.lt_of_succ_le le

local notation "L" => OrderedPolynomial.lattice witness

abbrev Flat := EdgeSubset witness

private theorem comparable_trans (X Y Z : Flat) (xy : intervalRel L X Y)
    (yz : intervalRel L Y Z) : intervalRel L X Z := by
  rcases xy with rfl|xy
  · exact yz
  rcases yz with rfl|yz
  · exact Or.inr xy
  have a := (mem_above L X Y).mp xy
  have b := (mem_above L Y Z).mp yz
  exact Or.inr ((mem_above L X Z).mpr
    ⟨b.1,fun e he => b.2.1 e (a.2.1 e he),Nat.lt_trans a.2.2 b.2.2⟩)

private theorem order_test {S T : Flat} (hs : IsFlat S) (ht : IsFlat T) :
    intervalRel L S T ↔ ∀ e, S e → T e := by
  constructor
  · rintro (eq|above')
    · subst T
      exact fun _ h => h
    · exact ((mem_above L S T).mp above').2.1
  · intro inc
    by_cases eq : S=T
    · exact Or.inl eq
    · exact Or.inr ((mem_above L S T).mpr
        ⟨(OrderedPolynomial.mem_flats witness T).mpr ht,inc,strict_rank hs inc eq⟩)

/-- On the witness the characteristic-kernel summation ranges over exactly
    the usual interval of flats ordered by inclusion. -/
theorem interval_characteristic {X Y : Flat} (xFlat : IsFlat X) (yFlat : IsFlat Y) (d : Nat) :
    chi L X Y d =
      ((OrderedPolynomial.lattice witness).entries.map (fun T =>
        if (∀ e, X e → T e) ∧ (∀ e, T e → Y e) ∧ orderedRank Y-orderedRank T=d
        then mobius L X T else 0)).sum := by
  refine (chi_interval L comparable_trans X Y d).trans ?_
  apply LatticeCharacteristic.sameSum (xs := (OrderedPolynomial.lattice witness).entries)
  intro t ht
  have tFlat := (OrderedPolynomial.mem_flats witness t).mp ht
  change (if intervalRel L X t ∧ intervalRel L t Y ∧ orderedRank Y - orderedRank t = d
          then mobius L X t else 0) = _
  simp only [order_test xFlat tFlat, order_test tFlat yFlat] <;> rfl

private theorem bounds (Y : Flat) (_ : Y ∈ (OrderedPolynomial.lattice witness).entries) :
    (OrderedPolynomial.lattice witness).rank Y ≤ (OrderedPolynomial.lattice witness).topRank :=
  OrderedPolynomial.ordered_bound Vertices.witness_simple_connected EdgeFlatPolynomial.witness_symmetric Y

private theorem nodup :
    (OrderedPolynomial.lattice witness).entries.Nodup := by
  have general (g : Graph) :
      (OrderedPolynomial.lattice g).entries.Nodup := by
    change (OrderedPolynomial.allFlats (cycleMatroid g)).Nodup
    exact OrderedPolynomial.allFlats_nodup (cycleMatroid g)
  exact general witness

theorem bottom_mem : OrderedPolynomial.bottom witness ∈ (OrderedPolynomial.lattice witness).entries :=
  (OrderedPolynomial.mem_flats witness _).mpr
    (OrderedPolynomial.bottom_flat Vertices.witness_simple_connected EdgeFlatPolynomial.witness_symmetric)

theorem top_normalization (i : Nat) :
    coeff L (OrderedPolynomial.top witness) i =
      if i = 0 then 1 else 0 := by
  have general (g : Graph) (j : Nat) :
      coeff (OrderedPolynomial.lattice g)
        (OrderedPolynomial.top g) j =
          if j = 0 then 1 else 0 := by
    have atTop :
        corank (OrderedPolynomial.lattice g)
          (OrderedPolynomial.top g) = 0 := by
      change orderedRank (OrderedPolynomial.top g) -
        orderedRank (OrderedPolynomial.top g) = 0
      exact Nat.sub_self _
    exact LatticePolynomial.rank_zero
      (OrderedPolynomial.lattice g)
      (OrderedPolynomial.top g) atTop j
  exact general witness i


theorem normalization {X : Flat} (atTop : corank L X=0) (i : Nat) :
    coeff L X i = if i=0 then 1 else 0 := rank_zero L X atTop i

theorem degree_bound {X : Flat} (pos : 0<corank L X) (i : Nat) (high : corank L X ≤ 2*i) :
    coeff L X i = 0 := high_degree L X i pos high

theorem flat_epw {X : Flat} (flat : IsFlat X) (i : Nat) :
    reverseP L X i = epw L (coeff L) X i :=
  epw_recurrence L bounds nodup ((OrderedPolynomial.mem_flats witness X).mpr flat) i

theorem bottom_epw (i : Nat) :
    (if i ≤ corank L (OrderedPolynomial.bottom witness) then
      OrderedPolynomial.ordinary witness (corank L (OrderedPolynomial.bottom witness)-i)
     else 0) =
    epw L (coeff L) (OrderedPolynomial.bottom witness) i :=
  epw_recurrence L bounds nodup bottom_mem i

/-- The ordinary finite-matroid definition specifies a unique coefficient
    family on the witness's flat-contraction intervals, including bottom. -/
theorem unique_ordinary (a : Flat → Nat → Int)
    (base : ∀ X, IsFlat X → corank L X=0 → ∀ i, a X i = if i=0 then 1 else 0)
    (degree : ∀ X, IsFlat X → 0<corank L X → ∀ i, corank L X≤2*i → a X i=0)
    (law : ∀ X, IsFlat X → ∀ i, reverseFamily L a X i = epw L a X i)
    (i : Nat) : OrderedPolynomial.ordinary witness i = a (OrderedPolynomial.bottom witness) i :=
  unique_epw L bounds nodup a
    (fun X mem => base X ((OrderedPolynomial.mem_flats witness X).mp mem))
    (fun X mem => degree X ((OrderedPolynomial.mem_flats witness X).mp mem))
    (fun X mem => law X ((OrderedPolynomial.mem_flats witness X).mp mem))
    bottom_mem i

end
end GraphicKL.WitnessEPW
