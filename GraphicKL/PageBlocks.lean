import GraphicKL.FlatSupport
import GraphicKL.PageExtensions

namespace GraphicKL.PageBlocks

private def expand (g : Graph) (vs seen : List Nat) : List Nat :=
  vs.filter fun u => seen.contains u || seen.any (fun v => g.adj v u)

private def explore (g : Graph) (vs steps seen : List Nat) : List Nat :=
  steps.foldl (fun acc _ => expand g vs acc) seen

/-- Any property invariant under an edge step persists throughout the very
    same finite search used in connectedBlock. -/
private theorem explore_invariant (g : Graph) (vs steps seen : List Nat) (P : Nat → Prop)
    (base : ∀ u ∈ seen, P u)
    (closed : ∀ v, P v → ∀ u ∈ vs, g.adj v u = true → P u) :
    ∀ u ∈ explore g vs steps seen, P u := by
  induction steps generalizing seen with
  | nil => exact base
  | cons j js ih =>
    apply ih (seen := expand g vs seen)
    intro u hu
    have h := List.mem_filter.mp hu
    have alt : u ∈ seen ∨ ∃ v ∈ seen, g.adj v u = true := by
      simpa using h.2
    rcases alt with old | ⟨v,hv,he⟩
    · exact base u old
    · exact closed v (base v hv) u h.1 he

theorem connected_invariant (g : Graph) (r : Nat) (vs : List Nat) (P : Nat → Prop)
    (c : connectedBlock g (r::vs) = true) (base : P r)
    (closed : ∀ v, P v → ∀ u ∈ r::vs, g.adj v u = true → P u) :
    ∀ u ∈ r::vs, P u := by
  change ((r::vs).all (fun u =>
    (explore g (r::vs) (List.range (r::vs).length) [r]).contains u)) = true at c
  intro u hu
  have seen := List.all_eq_true.mp c u hu
  have initial : ∀ v ∈ [r], P v := by
    intro v hv
    have e : v = r := by simpa using hv
    simpa [e] using base
  exact explore_invariant g (r::vs) (List.range (r::vs).length) [r] P initial closed u (by simpa using seen)

/-- A connected block containing an isolated vertex consists of that vertex
    alone. Both directions are included because Graph permits arbitrary
    adjacency tests. -/
theorem isolated_singleton (g : Graph) (vs : List Nat) (v : Nat)
    (c : connectedBlock g vs = true) (hv : v ∈ vs)
    (isolated : ∀ u ∈ vs, g.adj v u = false ∧ g.adj u v = false) :
    ∀ u ∈ vs, u = v := by
  cases vs with
  | nil => simp at hv
  | cons r vs =>
    by_cases h : r = v
    · apply connected_invariant g r vs (fun u => u = v) c h
      intro x hx u hu he
      subst x
      rw [(isolated u hu).1] at he
      contradiction
    · let P := fun x : Nat => x ∈ r::vs ∧ x ≠ v
      have base : P r := ⟨by simp,h⟩
      have ex := connected_invariant g r vs P c base (by
        intro x hx u hu he
        refine ⟨hu,?_⟩
        intro eq
        subst u
        rw [(isolated x hx.1).2] at he
        contradiction)
      exact False.elim ((ex v hv).2 rfl)



/-- A page whose two endpoints have been decoded cannot have any further
    neighbors, in either direction of the adjacency test. -/
theorem no_other_neighbor {v u a b : Nat} (hv : 32 ≤ v)
    (decoded : pageEnds corePairs (v - 32) = some (a, b))
    (ha : u ≠ a) (hb : u ≠ b) :
    witness.adj v u = false ∧ witness.adj u v = false := by
  have page : ¬ v < 32 := by omega
  by_cases core : u < 32
  · have spoke : isSpoke u v = false := by
      unfold isSpoke
      rw [decoded]
      change ((u == a) || (u == b)) = false
      have beqFalse (x : Nat) (hne : u ≠ x) : (u == x) = false := by
        cases h : (u == x) with
        | false => rfl
        | true => exact False.elim (hne (eq_of_beq h))
      rw [beqFalse a ha, beqFalse b hb] <;> rfl
    constructor <;>
      simp only [witness, ite_eq_right page, ite_eq_left core, spoke]
  · constructor <;>
      simp only [witness, ite_eq_right page, ite_eq_right core]

/-- The graph-specific classification used when counting its flats: either
    the block contains a core neighbor of a page, or it is a singleton. -/
theorem endpoint_or_singleton {v a b : Nat} (hv : 32 ≤ v)
    (decoded : pageEnds corePairs (v-32) = some (a,b))
    (vs : List Nat) (c : connectedBlock witness vs = true) (hp : v ∈ vs) :
    a ∈ vs ∨ b ∈ vs ∨ ∀ u ∈ vs, u = v := by
  by_cases ha : a ∈ vs
  · exact Or.inl ha
  by_cases hb : b ∈ vs
  · exact Or.inr (Or.inl hb)
  apply Or.inr
  apply Or.inr
  apply isolated_singleton witness vs v c hp
  intro u hu
  apply no_other_neighbor hv decoded
  · intro h
    exact ha (h ▸ hu)
  · intro h
    exact hb (h ▸ hu)

theorem page_in_flat {p : List Nat} (flat : p ∈ FlatSupport.flats witness)
    {v a b label : Nat} (hv : 32 ≤ v) (he : pageEnds corePairs (v-32) = some (a,b))
    (hl : label < blockCount p) (hp : v ∈ members p label) :
    a ∈ members p label ∨ b ∈ members p label ∨ ∀ u ∈ members p label, u = v := by
  have test := (List.mem_filter.mp flat).2
  have good : ∀ x < blockCount p, connectedBlock witness (members p x) = true := by
    simp at test
    exact test.2
  exact endpoint_or_singleton hv he _ (good label hl) hp

end GraphicKL.PageBlocks
