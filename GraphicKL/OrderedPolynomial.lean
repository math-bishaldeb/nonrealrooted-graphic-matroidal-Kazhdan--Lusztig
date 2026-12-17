import GraphicKL.OrderedFlatBridge
import GraphicKL.LatticePolynomial

namespace GraphicKL.OrderedPolynomial
open CycleMatroid OrderedFlatBridge GraphicFlats FlatConnectivity LatticePolynomial

noncomputable section
open Classical

/-- Flats of a finite closure matroid, enumerated directly on its ground type.
    Deduplication makes the membership and cardinality independent of the
    order or any repetitions in the ground enumeration. -/
def allFlats {E : Type} (M : FiniteClosureMatroid E) : List (E → Prop) :=
  EdgeFlatPolynomial.uniqueEntries (((EdgeFlatPolynomial.selections M.elements).map
    (fun xs e => e ∈ xs)).filter (fun S => decide (∀ e, S e ↔ M.cl S e)))

theorem allFlats_iff {E : Type} (M : FiniteClosureMatroid E) (S : E → Prop) :
    S ∈ allFlats M ↔ ∀ e, S e ↔ M.cl S e := by
  rw [allFlats,EdgeFlatPolynomial.mem_unique,List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · exact And.right
  · intro flat
    refine ⟨?_,flat⟩
    let p := fun e => decide (S e)
    apply List.mem_map.mpr
    refine ⟨M.elements.filter p,EdgeFlatPolynomial.select_filter p M.elements,?_⟩
    funext e
    apply propext
    simp [p,M.complete e]

theorem allFlats_nodup {E : Type} (M : FiniteClosureMatroid E) : (allFlats M).Nodup :=
  EdgeFlatPolynomial.unique_nodup _

def bottom (g : Graph) : EdgeSubset g := fun _ => False
def top (g : Graph) : EdgeSubset g := fun _ => True

/-- Fixed-ground lattice on the undirected edges, enumerating by the closure
    axiom of the cycle matroid and ranked by the graphic component formula. -/
def lattice (g : Graph) : Ranked (EdgeSubset g) where
  entries := allFlats (cycleMatroid g)
  below := fun S T => ∀ e, S e → T e
  rank := orderedRank
  topRank := orderedRank (top g)

theorem mem_flats (g : Graph) (F : EdgeSubset g) :
    F ∈ (lattice g).entries ↔ IsFlat F :=
  allFlats_iff (cycleMatroid g) F

theorem incidence_bottom (g : Graph) : incidence (bottom g) = LatticePolynomial.empty := by
  funext x y
  apply propext
  simp [incidence,bottom,LatticePolynomial.empty]

theorem incidence_top {g : Graph} (s : Symmetric g) (nl : Loopless g) :
    incidence (top g) = Ground g := by
  have closed : Closed g (Ground g) := by
    intro x y
    exact ⟨fun h => ⟨h,reach_edge h⟩,And.left⟩
  have eq : orderedOf g (Ground g) = top g := by
    funext e
    apply propext
    change Ground g e.val.1 e.val.2 ↔ True
    exact ⟨fun _ => trivial,fun _ => ((edge_mem g _ _).mp e.property).2⟩
  rw [← eq]
  exact incidence_ordered s nl closed

theorem bottom_flat {g : Graph} (c : Vertices.SimpleConnected g) (s : Symmetric g) :
    IsFlat (bottom g) := by
  apply (flat_iff s c.1 _).mpr
  rw [incidence_bottom]
  exact empty_closed c

theorem top_flat (g : Graph) : IsFlat (top g) := by
  intro e
  exact ⟨fun _ => subset_close (top g) e trivial,fun _ => trivial⟩

theorem ordered_bound {g : Graph} (c : Vertices.SimpleConnected g) (s : Symmetric g)
    (U : EdgeSubset g) : (lattice g).rank U ≤ (lattice g).topRank := by
  change edgeRank g (incidence U) ≤ edgeRank g (incidence (top g))
  rw [incidence_top s c.1]
  exact edge_rank_bounded c _

private theorem successor_perm {g : Graph} (s : Symmetric g) (nl : Loopless g)
    (X : EdgeSubset g) :
    ((above (lattice g) X).map incidence).Perm
      (above (edgeLattice g) (incidence X)) := by
  have source : (above (lattice g) X).Nodup :=
    (allFlats_nodup _).filter _
  have nd : (EdgeFlatPolynomial.positiveFlats g).Nodup :=
    (EdgeFlatPolynomial.flat_permutation s).nodup_iff.mpr
      (properClosures_nodup s)
  have target : (above (edgeLattice g) (incidence X)).Nodup :=
    nd.filter _
  apply UpperFlatMap.reindex _ _ incidence (orderedOf g) source target
  · intro S hs
    obtain ⟨member, inc, rank⟩ := (mem_above _ _ _).mp hs
    have flat := (flat_iff s nl S).mp ((mem_flats g S).mp member)
    have lt : edgeRank g (incidence X) < edgeRank g (incidence S) :=
      rank
    have pos : 0 < edgeRank g (incidence S) :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    refine ⟨?_, ordered_incidence S⟩
    apply (mem_above _ _ _).mpr
    exact ⟨(EdgeFlatPolynomial.flat_membership _ _).mpr ⟨flat, pos⟩,
      (order_iff X S).mp inc, lt⟩
  · intro F hf
    obtain ⟨member, inc, rank⟩ := (mem_above _ _ _).mp hf
    have closed := ((EdgeFlatPolynomial.flat_membership g F).mp member).1
    have inv := incidence_ordered s nl closed
    refine ⟨?_, inv⟩
    apply (mem_above _ _ _).mpr
    refine ⟨(mem_flats g _).mpr
      ((flat_iff s nl _).mpr (inv.symm ▸ closed)), ?_, ?_⟩
    · refine (order_iff X (orderedOf g F)).mpr ?_
      rw [inv]
      exact inc
    · change edgeRank g (incidence X) <
        edgeRank g (incidence (orderedOf g F))
      rw [inv]
      exact rank

theorem ordered_agrees {g : Graph} (s : Symmetric g) (nl : Loopless g)
    (S : EdgeSubset g) (i : Nat) :
    LatticePolynomial.coeff (lattice g) S i =
      LatticePolynomial.coeff (edgeLattice g) (incidence S) i := by
  apply invariant (lattice g) (edgeLattice g) incidence (fun _ => True)
  · intros; trivial
  · intro F _
    change edgeRank g (incidence (top g))-edgeRank g (incidence F) =
      edgeRank g (Ground g)-edgeRank g (incidence F)
    rw [incidence_top s nl]
  · intros; rfl
  · intro F _
    exact successor_perm s nl F
  · trivial

/-- Coefficients at the least flat of the ranked flat lattice of the cycle
    matroid. The ordered ground set contains exactly one copy of each edge. -/
def ordinary (g : Graph) (i : Nat) : Int :=
  LatticePolynomial.coeff (lattice g) (bottom g) i

theorem ordinary_agrees {g : Graph} (c : Vertices.SimpleConnected g) (s : Symmetric g) (i : Nat) :
    ordinary g i = EdgeFlatPolynomial.coeff g i := by
  unfold ordinary
  rw [ordered_agrees s c.1,incidence_bottom]
  exact edge_polynomial_agrees c s i

theorem witness_agrees (i : Nat) :
    ordinary witness i = EdgeFlatPolynomial.coeff witness i :=
  ordinary_agrees Vertices.witness_simple_connected EdgeFlatPolynomial.witness_symmetric i

end
end GraphicKL.OrderedPolynomial
