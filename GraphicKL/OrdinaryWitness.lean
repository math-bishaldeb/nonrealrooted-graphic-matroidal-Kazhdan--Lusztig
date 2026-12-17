import GraphicKL.OrderedPolynomial
import GraphicKL.SignedGap
import GraphicKL.WitnessEPW
import GraphicKL.NatCharacterization

namespace GraphicKL.OrdinaryWitness

/-- The signed, integer graph recurrence equals the coefficient at the bottom
    of the flat lattice of the undirected cycle matroid. -/
theorem signed_agrees {root g : Graph} (connected : Vertices.SimpleConnected root)
    (sym : FlatConnectivity.Symmetric root) (below : Palindromic.Below root g) (i : Nat) :
    SignedKL.coeff g i = OrderedPolynomial.ordinary g i := by
  have connG := GraphicContraction.descendant_connected below connected
  have symG := GraphicContraction.descendant_symmetric below sym
  exact (EdgeFlatPolynomial.signed_agrees connected sym g below i).symm.trans
    (OrderedPolynomial.ordinary_agrees connG symG i).symm

theorem witness_signed (i : Nat) :
    SignedKL.coeff witness i = OrderedPolynomial.ordinary witness i :=
  signed_agrees Vertices.witness_simple_connected EdgeFlatPolynomial.witness_symmetric .top i

/-- Integer log-concavity, indexed so that j=2 tests the middle coefficient 3. -/
def LogConcaveInt (a : Nat → Int) := ∀ j, a j * a (j+2) ≤ a (j+1) * a (j+1)

theorem coefficient_gap :
    OrderedPolynomial.ordinary witness 3 * OrderedPolynomial.ordinary witness 3 <
    OrderedPolynomial.ordinary witness 2 * OrderedPolynomial.ordinary witness 4 := by
  simpa only [← witness_signed] using SignedGap.coefficient_gap

theorem scaled_gap :
    (2 : Int)^92 * (OrderedPolynomial.ordinary witness 3 * OrderedPolynomial.ordinary witness 3) <
    OrderedPolynomial.ordinary witness 2 * OrderedPolynomial.ordinary witness 4 := by
  simpa only [← witness_signed] using SignedGap.scaled_gap92

theorem not_log_concave : ¬ LogConcaveInt (OrderedPolynomial.ordinary witness) := by
  intro h
  have le := h 2
  have lt := coefficient_gap
  change OrderedPolynomial.ordinary witness 2 * OrderedPolynomial.ordinary witness 4 ≤
    OrderedPolynomial.ordinary witness 3 * OrderedPolynomial.ordinary witness 3 at le
  omega

open OrderedFlatBridge LatticePolynomial LatticeCharacteristic

local notation "L" => OrderedPolynomial.lattice witness

/-- The three defining laws of Elias, Proudfoot and Wakefield on the flats
    of the fixed witness, written coefficient by coefficient. -/
structure EPWLaws (a : WitnessEPW.Flat → Nat → Int) : Prop where
  base : ∀ X, IsFlat X → corank L X=0 → ∀ i, a X i = if i=0 then 1 else 0
  degree : ∀ X, IsFlat X → 0<corank L X → ∀ i, corank L X≤2*i → a X i=0
  recurrence : ∀ X, IsFlat X → ∀ i, reverseFamily L a X i = epw L a X i

theorem ordinary_laws : EPWLaws (coeff L) where
  base := fun _ _ h i => WitnessEPW.normalization h i
  degree := fun _ _ pos i hi => WitnessEPW.degree_bound pos i hi
  recurrence := fun _ flat i => WitnessEPW.flat_epw flat i

/-- Any coefficient family satisfying the usual characteristic-polynomial
    recurrence on all witness flats has the same strict violation. -/
theorem gap_of_epw_laws {a : WitnessEPW.Flat → Nat → Int} (h : EPWLaws a) :
    let b := a (OrderedPolynomial.bottom witness)
    (2:Int)^92 * (b 3 * b 3) < b 2 * b 4 := by
  have equal := WitnessEPW.unique_ordinary a h.base h.degree h.recurrence
  simpa only [equal] using scaled_gap

theorem exists_epw_counterexample :
    ∃ a : WitnessEPW.Flat → Nat → Int,
      EPWLaws a ∧ ¬ LogConcaveInt (a (OrderedPolynomial.bottom witness)) :=
  ⟨coeff L, ordinary_laws, not_log_concave⟩

/-- Exact condition for comparing the original saturating Nat program on the
    whole contraction family against the ordinary polynomial in every degree. -/
theorem natural_agrees_iff {root : Graph} (connected : Vertices.SimpleConnected root)
    (sym : FlatConnectivity.Symmetric root) :
    (∀ g, Palindromic.Below root g → ∀ i, (klCoeff g i : Int) = OrderedPolynomial.ordinary g i) ↔
    (∀ g, Palindromic.Below root g → ∀ i, 0 ≤ OrderedPolynomial.ordinary g i) := by
  constructor
  · intro h g hg i
    rw [← h g hg i]
    exact Int.natCast_nonneg _
  · intro h g hg i
    have pos (m : Graph) (hm : Palindromic.Below root m) (j : Nat) : 0 ≤ SignedKL.coeff m j := by
      rw [signed_agrees connected sym hm j]
      exact h m hm j
    exact (SignedKL.cast_klCoeff pos g hg i).trans (signed_agrees connected sym hg i)

theorem nat_cast_of_residual (pos : NatCharacterization.ResidualNonnegative)
    {g : Graph} (below : Palindromic.Below witness g) (i : Nat) :
    (klCoeff g i : Int) = OrderedPolynomial.ordinary g i :=
  ((NatCharacterization.all_casts_iff_residual.mpr pos) g below i).trans
    (signed_agrees Vertices.witness_simple_connected EdgeFlatPolynomial.witness_symmetric below i)

end GraphicKL.OrdinaryWitness
