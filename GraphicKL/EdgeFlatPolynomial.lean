import GraphicKL.GraphicContraction
import GraphicKL.SignedKL

namespace GraphicKL.EdgeFlatPolynomial
open GraphicFlats FlatConnectivity

/-- All oriented incidences in the ambient graph. On an undirected graph a
closed subset contains both orientations of each of its edges. -/
def incidences (g : Graph) : List Edge :=
  (List.range g.order).flatMap fun u =>
    ((List.range g.order).filter (g.adj u)).map (fun v => (u,v))

theorem mem_incidences {g : Graph} {u v : Nat} :
    (u,v) ∈ incidences g ↔ Ground g u v := by
  constructor
  · intro h
    obtain ⟨x,hx,hrow⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hrow
    have a : x=u := congrArg Prod.fst eq
    have b : y=v := congrArg Prod.snd eq
    subst u
    subst v
    obtain ⟨bound,adj⟩ := List.mem_filter.mp hy
    exact ⟨List.mem_range.mp hx,List.mem_range.mp bound,adj⟩
  · rintro ⟨hu,hv,h⟩
    exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hu,List.mem_map.mpr
      ⟨v,List.mem_filter.mpr ⟨List.mem_range.mpr hv,h⟩,rfl⟩⟩

def selections {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => selections xs ++ (selections xs).map (x :: ·)

theorem select_filter {α : Type} (q : α → Bool) (xs : List α) :
    xs.filter q ∈ selections xs := by
  induction xs with
  | nil => simp [selections]
  | cons x xs ih =>
    cases e : q x <;> simp [selections,e,ih]

private def setOfEdges (xs : List Edge) : EdgeSet := fun u v => (u,v) ∈ xs

noncomputable section
open Classical

def uniqueEntries {α : Type} : List α → List α
  | [] => []
  | x::xs => if x ∈ xs then uniqueEntries xs else x::uniqueEntries xs

theorem mem_unique {α : Type} (x : α) (xs : List α) :
    x ∈ uniqueEntries xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueEntries]
  | cons y ys ih =>
    by_cases h : y ∈ ys <;> simp [uniqueEntries,h,ih] <;> grind

theorem unique_nodup {α : Type} (xs : List α) :
    (uniqueEntries xs).Nodup := by
  induction xs with
  | nil => simp [uniqueEntries]
  | cons x xs ih => by_cases h : x ∈ xs <;> simp [uniqueEntries,h,mem_unique,ih]

private theorem bool_test (P : Prop) [Decidable P] :
    (if P then true else false) = true ↔ P := by
  by_cases h : P <;> simp [h]

/-- Flat enumeration from the entire edge powerset, closure and graphic
rank. It is independent of the restricted-growth vertex-partition list. -/
def positiveFlats (g : Graph) : List EdgeSet :=
  uniqueEntries (((selections (incidences g)).map setOfEdges).filter
    (fun F => if Closed g F ∧ 0 < edgeRank g F then true else false))

theorem flat_membership (g : Graph) (F : EdgeSet) :
    F ∈ positiveFlats g ↔ Closed g F ∧ 0 < edgeRank g F := by
  rw [positiveFlats,mem_unique,List.mem_filter]
  simp only [bool_test]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  let pred := fun e : Edge => if F e.1 e.2 then true else false
  refine List.mem_map.mpr ⟨(incidences g).filter pred,select_filter pred _,?_⟩
  funext u v
  apply propext
  change (u,v) ∈ (incidences g).filter pred ↔ F u v
  simp only [List.mem_filter,mem_incidences, pred,bool_test]
  exact ⟨And.right,fun uv => ⟨supported_closed h.1 u v uv,uv⟩⟩

theorem perm_of_same {α : Type} (xs ys : List α) (nx : xs.Nodup) (ny : ys.Nodup)
    (mem : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup nx ny).mpr mem

theorem flat_permutation {g : Graph} (sym : Symmetric g) :
    (positiveFlats g).Perm (properClosures g) :=
  perm_of_same _ _ (unique_nodup _) (properClosures_nodup sym)
    (fun F => (flat_membership g F).trans (mem_properClosures sym).symm)

theorem perm_sum {α : Type} {xs ys : List α} (p : xs.Perm ys) (w : α → Int) :
    (xs.map w).sum = (ys.map w).sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y _ =>
    simp only [List.map_cons, List.sum_cons]
    rw [← Int.add_assoc, ← Int.add_assoc, Int.add_comm (w y) (w x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def minor (g : Graph) (F : EdgeSet) := quotient g (components g F)

def flatSum (a : Graph → Nat → Int) (g : Graph) (j : Nat) : Int :=
  ((positiveFlats g).map fun F => let d := edgeRank g F
    if d ≤ j then a (minor g F) (j-d) else 0).sum

private theorem sum_congr_on {α : Type} (xs : List α) (f h : α → Int)
    (same : ∀ x ∈ xs, f x = h x) :
    (xs.map f).sum = (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := same x (by simp)
    have tail := ih (fun y hy => same y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, head, tail]

theorem sum_agrees (a : Graph → Nat → Int) (g : Graph) (sym : Symmetric g) (j : Nat) :
    flatSum a g j = SignedKL.proper a g j := by
  rw [flatSum, perm_sum (flat_permutation sym), properClosures,
    SignedKL.proper, List.map_map]
  apply sum_congr_on
  intro p hp
  obtain ⟨ok, _, connected⟩ := (mem_flat_iff g p).mp hp
  simp only [Function.comp_apply, minor, rank_internal sym ok connected,
    components_internal sym ok connected]

private theorem proper_congr_on {a b : Graph → Nat → Int} {g : Graph} (d : Nat)
    (same : ∀ p ∈ FlatSupport.flats g, ∀ j,
      a (quotient g p) j = b (quotient g p) j) :
    SignedKL.proper a g d = SignedKL.proper b g d := by
  simp only [SignedKL.proper]
  apply sum_congr_on
  intro p hp
  by_cases h : g.order - blockCount p ≤ d
  · simp only [ite_eq_left h, same p hp]
  · simp only [ite_eq_right h]

/-- The integer polynomial specified by rank zero, the KL degree bound and
palindromicity of the flat Z sum. The coefficient recursion here uses
positive-rank edge flats and their graphic ranks. -/
private def edgeStep (a : Graph → Nat → Int) (g : Graph) (i : Nat) : Int :=
  let r := edgeRank g (Ground g)
  if r=0 then (if i=0 then 1 else 0)
  else if r ≤ 2*i then 0
  else flatSum a g (r-i) - flatSum a g i

private def edgeFuel : Nat → Graph → Nat → Int
  | 0,_,_ => 0
  | n+1,g,i => edgeStep (edgeFuel n) g i

def coeff (g : Graph) (i : Nat) : Int := edgeFuel (g.order+1) g i

private theorem agreeFuel {root : Graph} (c : Vertices.SimpleConnected root) (s : Symmetric root)
    (n : Nat) (g : Graph) (hg : Palindromic.Below root g) (hn : g.order < n) (i : Nat) :
    edgeFuel n g i = SignedKL.coeff g i := by
  induction n generalizing g i with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    have con := GraphicContraction.descendant_connected hg c
    have sym := GraphicContraction.descendant_symmetric hg s
    have r := GraphicContraction.ground_rank con
    change edgeStep (edgeFuel n) g i = SignedKL.coeff g i
    simp only [edgeStep, r]
    by_cases tiny : g.order ≤ 1
    · have rankZero : g.order - 1 = 0 := Nat.sub_eq_zero_of_le tiny
      rw [ite_eq_left rankZero, SignedKL.rank_zero g tiny i]
    · have rank : 1 < g.order := Nat.lt_of_not_ge tiny
      have nonzero : g.order - 1 ≠ 0 := by grind
      rw [ite_eq_right nonzero]
      by_cases high : g.order - 1 ≤ 2*i
      · rw [ite_eq_left high, SignedKL.high_degree g rank i high]
      · have low : 2*i < g.order - 1 := Nat.lt_of_not_ge high
        have same (d : Nat) :
            flatSum (edgeFuel n) g d = SignedKL.proper SignedKL.coeff g d := by
          rw [sum_agrees _ _ sym]
          apply proper_congr_on
          intro p hp j
          have drop : (quotient g p).order < g.order :=
            FlatSupport.proper_order hp
          have enough : (quotient g p).order < n :=
            Nat.lt_of_lt_of_le drop (Nat.le_of_lt_succ hn)
          exact ih (quotient g p) (.contract hg hp) enough j
        rw [ite_eq_right high, SignedKL.low_degree g rank i low,
          same (g.order-1-i), same i]

theorem signed_agrees {root : Graph} (c : Vertices.SimpleConnected root) (s : Symmetric root)
    (g : Graph) (hg : Palindromic.Below root g) (i : Nat) :
    coeff g i = SignedKL.coeff g i :=
  agreeFuel c s (g.order+1) g hg (Nat.lt_succ_self g.order) i

private theorem bne_symmetric (u v : Nat) : (u != v) = (v != u) := by
  by_cases h : u = v
  · subst v
    rfl
  · have uv : (u != v) = true := bne_iff_ne.mpr h
    have vu : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    exact uv.trans vu.symm

theorem witness_symmetric : Symmetric witness := by
  intro u v
  by_cases x : u < 32 <;> by_cases y : v < 32
  · simp only [witness, ite_eq_left x, ite_eq_left y]
    exact bne_symmetric u v
  · simp [witness, x, y]
  · simp [witness, x, y]
  · simp [witness, x, y]

theorem signed_witness (i : Nat) : coeff witness i = SignedKL.coeff witness i :=
  signed_agrees Vertices.witness_simple_connected witness_symmetric witness .top i

def NonnegativeBelow (g : Graph) : Prop :=
  ∀ m, Palindromic.Below g m → ∀ i, 0 ≤ coeff m i

theorem natural_agrees (h : NonnegativeBelow witness)
    (g : Graph) (hg : Palindromic.Below witness g) (i : Nat) :
    (klCoeff g i : Int) = coeff g i := by
  have same := signed_agrees Vertices.witness_simple_connected witness_symmetric
  have pos (m : Graph) (hm : Palindromic.Below witness m) (j : Nat) :
      0 ≤ SignedKL.coeff m j := (same m hm j) ▸ h m hm j
  exact (SignedKL.cast_klCoeff pos g hg i).trans (same g hg i).symm

theorem edge_gap_of_nonnegative (h : NonnegativeBelow witness) :
    (2:Int)^78 * (coeff witness 3 * coeff witness 3) < coeff witness 2 * coeff witness 4 := by
  rw [← natural_agrees h witness .top 3,← natural_agrees h witness .top 2,
    ← natural_agrees h witness .top 4]
  have z := Int.ofNat_lt.mpr CompletedBounds.coefficient_gap
  have castTwo : ((2 : Nat) : Int) = (2 : Int) := rfl
  simpa only [Int.natCast_mul, Int.natCast_pow, castTwo] using z

end
end GraphicKL.EdgeFlatPolynomial
