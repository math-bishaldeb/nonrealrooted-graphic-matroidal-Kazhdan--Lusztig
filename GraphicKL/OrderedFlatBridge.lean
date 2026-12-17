import GraphicKL.CycleMatroid
import GraphicKL.EdgeFlatPolynomial

namespace GraphicKL.OrderedFlatBridge
open CycleMatroid GraphicFlats FlatConnectivity

def Loopless (g : Graph) := ∀ u < g.order, g.adj u u = false

private theorem reverse_ground {g : Graph} (sym : Symmetric g) {u v : Nat}
    (h : Ground g u v) : Ground g v u :=
  ⟨h.2.1,h.1,(sym u v) ▸ h.2.2⟩

private theorem representative {g : Graph} (sym : Symmetric g) (noLoops : Loopless g)
    {u v : Nat} (h : Ground g u v) : ∃ e : GroundEdge g, ends e u v := by
  have ne : u ≠ v := by
    intro eq
    subst v
    have bad := noLoops u h.1
    have yes := h.2.2
    rw [bad] at yes
    contradiction
  by_cases order : u < v
  · exact ⟨⟨(u,v),(edge_mem g u v).mpr ⟨order,h⟩⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(v,u),(edge_mem g v u).mpr ⟨by omega,reverse_ground sym h⟩⟩,Or.inr ⟨rfl,rfl⟩⟩

theorem incidence_closure {g : Graph} (sym : Symmetric g) (noLoops : Loopless g)
    (S : EdgeSubset g) : incidence (close S) = closure g (incidence S) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨d,reach,dir⟩
    have ambient := ((edge_mem g _ _).mp d.property).2
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ambient,reach⟩
    · exact ⟨reverse_ground sym ambient,reach_symm reach⟩
  · rintro ⟨ground,reach⟩
    obtain ⟨d,dir⟩ := representative sym noLoops ground
    refine ⟨d,?_,dir⟩
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact reach
    · exact reach_symm reach

def IsFlat {g : Graph} (S : EdgeSubset g) := ∀ e, S e ↔ (cycleMatroid g).cl S e

def orderedOf (g : Graph) (F : EdgeSet) : EdgeSubset g := fun e => F e.val.1 e.val.2

theorem ordered_incidence {g : Graph} (S : EdgeSubset g) : orderedOf g (incidence S) = S := by
  funext e
  exact propext (incidence_at S e)

private theorem reverse_closed {g : Graph} (sym : Symmetric g) {F : EdgeSet}
    (flat : Closed g F) {u v : Nat} (h : F u v) : F v u := by
  have both := (flat _ _).mp h
  exact (flat v u).mpr ⟨reverse_ground sym both.1,reach_symm both.2⟩

theorem incidence_ordered {g : Graph} (sym : Symmetric g) (noLoops : Loopless g)
    {F : EdgeSet} (flat : Closed g F) : incidence (orderedOf g F) = F := by
  funext u v
  apply propext
  constructor
  · rintro ⟨d,hd,dir⟩
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hd
    · exact reverse_closed sym flat hd
  · intro h
    obtain ⟨e,dir⟩ := representative sym noLoops (supported_closed flat u v h)
    refine ⟨e,?_,dir⟩
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact reverse_closed sym flat h

theorem flat_iff {g : Graph} (sym : Symmetric g) (noLoops : Loopless g) (S : EdgeSubset g) :
    IsFlat S ↔ Closed g (incidence S) := by
  constructor
  · intro flat
    have eq : S = close S := funext fun e => propext (flat e)
    intro u v
    change incidence S u v ↔ closure g (incidence S) u v
    rw [← incidence_closure sym noLoops S]
    have same := congrArg (fun T : EdgeSubset g => incidence T u v) eq
    exact ⟨Eq.mp same,Eq.mpr same⟩
  · intro h e
    exact ((incidence_at S e).symm.trans (h _ _)).trans (closure_criterion g S e).symm

noncomputable def orderedRank {g : Graph} (S : EdgeSubset g) := edgeRank g (incidence S)

abbrev OrderedFlat (g : Graph) := {S : EdgeSubset g // IsFlat S}
abbrev OrientedFlat (g : Graph) := {F : EdgeSet // Closed g F}

def toOriented {g : Graph} (sym : Symmetric g) (h : Loopless g) (S : OrderedFlat g) :
    OrientedFlat g := ⟨incidence S.val,(flat_iff sym h S.val).mp S.property⟩

def toOrdered {g : Graph} (sym : Symmetric g) (h : Loopless g) (F : OrientedFlat g) :
    OrderedFlat g := ⟨orderedOf g F.val,(flat_iff sym h _).mpr (by
      rw [incidence_ordered sym h F.property]; exact F.property)⟩

theorem ordered_inverse {g : Graph} (sym : Symmetric g) (h : Loopless g) (S : OrderedFlat g) :
    toOrdered sym h (toOriented sym h S) = S := Subtype.ext (ordered_incidence S.val)

theorem oriented_inverse {g : Graph} (sym : Symmetric g) (h : Loopless g) (F : OrientedFlat g) :
    toOriented sym h (toOrdered sym h F) = F := Subtype.ext (incidence_ordered sym h F.property)

theorem order_iff {g : Graph} (S T : EdgeSubset g) :
    (∀ e, S e → T e) ↔ (∀ u v, incidence S u v → incidence T u v) := by
  constructor
  · rintro le u v ⟨e,hs,ends'⟩
    exact ⟨e,le e hs,ends'⟩
  · intro le e he
    exact (incidence_at T e).mp (le _ _ ((incidence_at S e).mpr he))

theorem rank_of_flat {g : Graph} (sym : Symmetric g) (noLoops : Loopless g) (F : OrientedFlat g) :
    orderedRank (toOrdered sym noLoops F).val = edgeRank g F.val := by
  change edgeRank g (incidence (orderedOf g F.val)) = _
  rw [incidence_ordered sym noLoops F.property]

/-- The positive-rank summation domain of the edge-flat polynomial is exactly
    the image of the positive-rank flats of the finite cycle matroid. -/
theorem summation_domain {g : Graph} (sym : Symmetric g) (noLoops : Loopless g) (F : EdgeSet) :
    F ∈ EdgeFlatPolynomial.positiveFlats g ↔
      ∃ S : OrderedFlat g, incidence S.val = F ∧ 0 < orderedRank S.val := by
  rw [EdgeFlatPolynomial.flat_membership]
  constructor
  · rintro ⟨flat,positive⟩
    let o : OrientedFlat g := ⟨F,flat⟩
    exact ⟨toOrdered sym noLoops o,incidence_ordered sym noLoops flat,
      (rank_of_flat sym noLoops o).symm ▸ positive⟩
  · rintro ⟨S,rfl,positive⟩
    exact ⟨(flat_iff sym noLoops S.val).mp S.property,positive⟩

theorem witness_domain (F : EdgeSet) :
    F ∈ EdgeFlatPolynomial.positiveFlats witness ↔
      ∃ S : OrderedFlat witness, incidence S.val = F ∧ 0 < orderedRank S.val :=
  summation_domain EdgeFlatPolynomial.witness_symmetric Vertices.witness_simple_connected.1 F

end GraphicKL.OrderedFlatBridge
