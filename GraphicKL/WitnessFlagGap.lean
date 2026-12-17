import GraphicKL.WhitneyFlags
import GraphicKL.OrdinaryWitness

namespace GraphicKL.WitnessFlagGap
open LatticePolynomial OrderedPolynomial WhitneyFlags

noncomputable section
local notation "L" => OrderedPolynomial.lattice witness
local notation "bot" => OrderedPolynomial.bottom witness

theorem witness_corank : corank L bot = 100383 := by
  have general (g : Graph)
      (c : Vertices.SimpleConnected g)
      (s : FlatConnectivity.Symmetric g) :
      corank (OrderedPolynomial.lattice g)
        (OrderedPolynomial.bottom g) = g.order - 1 := by
    change GraphicFlats.edgeRank g
        (CycleMatroid.incidence (OrderedPolynomial.top g)) -
      GraphicFlats.edgeRank g
        (CycleMatroid.incidence (OrderedPolynomial.bottom g)) =
      g.order - 1
    rw [OrderedPolynomial.incidence_top s c.1,
        OrderedPolynomial.incidence_bottom,
        LatticePolynomial.empty_rank,
        Nat.sub_zero,
        GraphicContraction.ground_rank c]
  have h := general witness
    Vertices.witness_simple_connected
    EdgeFlatPolynomial.witness_symmetric
  exact h.trans (congrArg (fun n : Nat => n - 1) order_eq)

/-- Flag Whitney number of the undirected witness cycle matroid, specified by
the successive coranks of the flats above the empty flat. -/
def W (word : List Nat) : Int := whitney L word bot

def flagCoefficient (i : Nat) : Int := (expansion (i+1) 100383 i).eval W

theorem ordinary_from_flags (i : Nat) :
    OrderedPolynomial.ordinary witness i = flagCoefficient i := by
  unfold flagCoefficient W OrderedPolynomial.ordinary
  rw [← witness_corank]
  exact (expansion_correct L (fun y _ => ordered_bound Vertices.witness_simple_connected
    EdgeFlatPolynomial.witness_symmetric y) (i+1) bot i (by omega)).symm

/-- Instantiation of the flag identity at the three needed degrees.
The inequality comes from the existing signed connected-partition bounds. -/
theorem flag_gap :
    (2:Int)^92 * (flagCoefficient 3 * flagCoefficient 3) <
      flagCoefficient 2 * flagCoefficient 4 := by
  simpa only [← ordinary_from_flags] using OrdinaryWitness.scaled_gap

/-- State the failure for any ordinary EPW family on the witness. The three
EPW laws specify the polynomial. Its existence is supplied by ordinary_laws. -/

theorem ordinary_gap_of_flags {a : WitnessEPW.Flat → Nat → Int}
    (h : OrdinaryWitness.EPWLaws a) :
    a bot 3 * a bot 3 < a bot 2 * a bot 4 := by
  have eq := WitnessEPW.unique_ordinary a h.base h.degree h.recurrence
  have gap := flag_gap
  simp only [← ordinary_from_flags] at gap
  rw [eq 2, eq 3, eq 4] at gap
  have sq : 0 ≤ a bot 3 * a bot 3 := by
    by_cases pos : 0 ≤ a bot 3
    · exact Int.mul_nonneg pos pos
    · have neg : 0 ≤ -a bot 3 := by grind
      have prod := Int.mul_nonneg neg neg
      rw [Int.neg_mul_neg] at prod
      exact prod
  have factor : (1 : Int) ≤ 2^92 := by simp
  have scaled := Int.mul_le_mul_of_nonneg_right factor sq
  rw [Int.one_mul] at scaled
  exact Int.lt_of_le_of_lt scaled gap

/-- Compute each interval polynomial from flag counts on the same fixed edge ground. -/
def family (x : WitnessEPW.Flat) (i : Nat) : Int :=
  (expansion (i+1) (corank L x) i).eval (fun s => whitney L s x)

theorem family_eq : family = coeff L := by
  funext x i
  exact expansion_correct L (fun y _ => ordered_bound Vertices.witness_simple_connected
    EdgeFlatPolynomial.witness_symmetric y) (i+1) x i (by omega)

theorem family_laws : OrdinaryWitness.EPWLaws family := by
  rw [family_eq]
  exact OrdinaryWitness.ordinary_laws

/-- A single closed statement for the family built from the flag numbers. -/
theorem counterexample :
    OrdinaryWitness.EPWLaws family ∧ ¬ OrdinaryWitness.LogConcaveInt (family bot) := by
  refine ⟨family_laws, ?_⟩
  intro lc
  have gap := ordinary_gap_of_flags family_laws
  have upper := lc 2
  change family bot 2 * family bot 4 ≤ family bot 3 * family bot 3 at upper
  omega

end
end GraphicKL.WitnessFlagGap
