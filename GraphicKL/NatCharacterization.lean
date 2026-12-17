import GraphicKL.CharacteristicAction
import GraphicKL.Clique32
import GraphicKL.EdgeFlatPolynomial
import GraphicKL.Lifting

namespace GraphicKL.NatCharacterization
open CharacteristicAction FlatSupport CompleteQuotients PartitionSums

/-- Regard a family of natural coefficient sequences as integer sequences. -/
def integerFamily (a : Graph → Nat → Nat) : Family := fun g i => (a g i : Int)

/-- The original natural recursion agrees with *any* natural family satisfying
    the ordinary EPW characteristic recurrence and its two normalization laws.
    No separate nonnegativity or signed-subtraction assumption is needed. -/
theorem agrees_with_natural_epw {root : Graph} (a : Graph → Nat → Nat)
    (base : ∀ g, Palindromic.Below root g → g.order ≤ 1 → ∀ i,
      a g i = if i = 0 then 1 else 0)
    (degree : ∀ g, Palindromic.Below root g → 1 < g.order →
      ∀ i, rank g ≤ 2*i → a g i = 0)
    (epw : ∀ g, Palindromic.Below root g → ∀ i,
      bar (integerFamily a) g i = characteristic (integerFamily a) g i)
    (g : Graph) (hg : Palindromic.Below root g) (i : Nat) : klCoeff g i = a g i := by
  have signed (u : Graph) (hu : Palindromic.Below root u) (j : Nat) :
      SignedKL.coeff u j = (a u j : Int) := by
    apply unique_on_descendants (integerFamily a) _ _ epw u hu j
    · intro v hv hs k
      unfold integerFamily
      rw [base v hv hs k]
      by_cases h : k = 0 <;> simp [h]
    · intro v hv hs k hk
      simp [integerFamily,degree v hv hs k hk]
  have pos (u : Graph) (hu : Palindromic.Below root u) (j : Nat) :
      0 ≤ SignedKL.coeff u j := by
    rw [signed u hu j]
    exact Int.natCast_nonneg _
  have e := (SignedKL.cast_klCoeff pos g hg i).trans (signed g hg i)
  omega

/-- Proper contractions taken in several steps can be performed in one step
    by composing the connected vertex partitions. -/
theorem direct_of_below {g : Graph} (h : Palindromic.Below witness g) :
    g = witness ∨ ∃ p ∈ flats witness, g = quotient witness p := by
  induction h with
  | top => exact .inl rfl
  | @contract u q _ hq ih =>
    right
    rcases ih with rfl | ⟨p,hp,rfl⟩
    · exact ⟨q,hq,rfl⟩
    · have pp := (List.mem_filter.mp hp).1
      have qq := (List.mem_filter.mp hq).1
      exact ⟨ComposeFlats.fuse p q,
        Lifting.fuse_flat EdgeFlatPolynomial.witness_symmetric hp hq,
        ComposeFlats.quotient_agrees pp (valid _ _ qq).1⟩

/-- In a partition with a block missing the core, that block consists of one
    page vertex. Its two endpoints give at most two neighbors in the quotient.
    A complete quotient of this type therefore has at most three vertices. -/
theorem uncovered_clique_order {p : List Nat} (hp : p ∈ flats witness)
    (uncovered : FiveSums.covered p ≠ true) (clique : IsClique (quotient witness p)) :
    blockCount p ≤ 3 := by
  classical
  have missing : ∃ label < blockCount p, ∀ v < 32, p[v]? ≠ some label := by
    apply Classical.byContradiction
    intro none
    apply uncovered
    apply List.all_eq_true.mpr
    intro label hl
    apply List.any_eq_true.mpr
    have covered : ∃ v < 32, p[v]? = some label := by
      apply Classical.byContradiction
      intro no
      exact none ⟨label,List.mem_range.mp hl,fun v hv hvv => no ⟨v,hv,hvv⟩⟩
    obtain ⟨v,hv,e⟩ := covered
    exact ⟨v,List.mem_range.mpr hv,by simp [e]⟩
  obtain ⟨label,hl,miss⟩ := missing
  obtain ⟨len,_,full⟩ := valid _ _ (List.mem_filter.mp hp).1
  obtain ⟨v,hv,ev⟩ := List.mem_iff_getElem.mp (full label hl)
  have vm : v ∈ members p label := mem_members.mpr ⟨hv,by simp [hv,ev]⟩
  have page : 32 ≤ v := by
    have outside : ¬ v < 32 := fun core => miss v core (mem_members.mp vm).2
    omega
  obtain ⟨a,b,ab,b32,decoded,choices⟩ :=
    Vertices.flat_page_choices hp page (by omega) hl vm
  have singleton : ∀ u ∈ members p label, u = v := by
    rcases choices with ma | mb | only
    · exact False.elim (miss a (by omega) (mem_members.mp ma).2)
    · exact False.elim (miss b b32 (mem_members.mp mb).2)
    · exact only
  let labels := [label, Encoding.read p a, Encoding.read p b]
  have sub : List.range (blockCount p) ⊆ labels := by
    intro j hj
    by_cases same : label = j
    · simp [labels,same]
    have e := clique label hl j (List.mem_range.mp hj) same
    simp only [quotient,Bool.and_eq_true,bne_iff_ne,List.any_eq_true] at e
    obtain ⟨_,u,um,w,wm,uw⟩ := e
    have uv := singleton u um
    subst u
    have wb : w = a ∨ w = b := by
      by_cases ha : w = a
      · exact .inl ha
      by_cases hb : w = b
      · exact .inr hb
      have no := (PageBlocks.no_other_neighbor page decoded ha hb).1
      simp [no] at uw
    have read : Encoding.read p w = j := by simp [Encoding.read,(mem_members.mp wm).2]
    rcases wb with rfl | rfl <;> simp [labels,read]
  have bound := List.nodup_range.length_le_of_subset sub
  simpa [labels] using bound

theorem descendant_clique_order {g : Graph} (h : Palindromic.Below witness g)
    (clique : IsClique g) : g.order ≤ 32 := by
  rcases direct_of_below h with rfl | ⟨p,hp,rfl⟩
  · have e := clique 32 (by rw [order_eq]; decide) 33 (by rw [order_eq]; decide) (by decide)
    simp [witness] at e
  · change blockCount p ≤ 32
    by_cases cv : FiveSums.covered p = true
    · exact Clique32.covered_order cv
    · have b := uncovered_clique_order hp cv clique
      omega

/-- Descendants for which a covered first contraction already supplies all
    coefficients from the complete-graph table. -/
def CoveredBelow (g : Graph) : Prop :=
  ∃ p ∈ flats witness, FiveSums.covered p = true ∧ Palindromic.Below (quotient witness p) g

/-- Only these signed coefficients need independent positivity input for a
    global identification of the natural recursion on this witness. -/
def ResidualNonnegative : Prop :=
  ∀ g, Palindromic.Below witness g → ¬ CoveredBelow g → ¬ IsClique g →
    ∀ i, 0 < i → 2*i < g.order-1 → 0 ≤ SignedKL.coeff g i

theorem all_casts_iff_residual :
    (∀ g, Palindromic.Below witness g → ∀ i, (klCoeff g i : Int) = SignedKL.coeff g i) ↔
      ResidualNonnegative := by
  rw [SignedKL.all_casts_iff_nonnegative]
  constructor
  · intro pos g hg _ _ i _ _
    exact pos g hg i
  · intro residual g hg i
    classical
    by_cases cv : CoveredBelow g
    · obtain ⟨p,hp,c,h⟩ := cv
      exact (Clique32.covered_descendant hp c h i).2
    by_cases clique : IsClique g
    · rw [Clique32.signed_agree g i clique (descendant_clique_order hg clique)]
      exact Int.natCast_nonneg _
    by_cases zero : i = 0
    · subst i
      rw [SignedClique.constant_agree]
      exact Int.natCast_nonneg _
    by_cases low : 2*i < g.order-1
    · exact residual g hg cv clique i (by omega) low
    by_cases small : g.order ≤ 1
    · rw [SignedKL.rank_zero g small i]
      simp [zero]
    · rw [SignedKL.high_degree g (by omega) i (by omega)]
      decide

end GraphicKL.NatCharacterization
