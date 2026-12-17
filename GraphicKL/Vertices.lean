import GraphicKL.PageBlocks

namespace GraphicKL.Vertices

theorem decode (es : List Edge) (i : Nat) (hi : i < pageTotal es) :
    ∃ e ∈ es, pageEnds es i = some e := by
  induction es generalizing i with
  | nil => simp [pageTotal] at hi
  | cons e es ih =>
    by_cases h : i < pageCount e
    · exact ⟨e,by simp,by simp [pageEnds,h]⟩
    · change i < pageCount e + pageTotal es at hi
      obtain ⟨d,hd,eq⟩ := ih (i-pageCount e) (by omega)
      exact ⟨d,by simp [hd],by simp [pageEnds,h,eq]⟩

set_option maxRecDepth 10000 in
private theorem core_edges_valid :
    corePairs.all (fun e => decide (e.1 < e.2 ∧ e.2 < 32)) = true := by decide

theorem page_endpoints (v : Nat) (lo : 32 ≤ v) (hi : v < witness.order) :
    ∃ a b, a < b ∧ b < 32 ∧ pageEnds corePairs (v-32) = some (a,b) := by
  change v < 32 + pageTotal corePairs at hi
  obtain ⟨⟨a,b⟩,mem,found⟩ := decode corePairs (v-32) (by omega)
  have val := List.all_eq_true.mp core_edges_valid (a,b) mem
  have ord : a < b ∧ b < 32 := by simpa using val
  exact ⟨a,b,ord.1,ord.2,found⟩

theorem flat_page_choices {p : List Nat} (h : p ∈ FlatSupport.flats witness)
    {v label : Nat} (page : 32 ≤ v) (bound : v < witness.order) (hl : label < blockCount p)
    (hv : v ∈ members p label) :
    ∃ a b, a < b ∧ b < 32 ∧ pageEnds corePairs (v-32) = some (a,b) ∧
      (a ∈ members p label ∨ b ∈ members p label ∨ ∀ u ∈ members p label, u = v) := by
  obtain ⟨a,b,hab,hb,he⟩ := page_endpoints v page bound
  exact ⟨a,b,hab,hb,he,PageBlocks.page_in_flat h page he hl hv⟩

inductive Walk (g : Graph) : Nat → Nat → Prop where
  | refl {u} : u < g.order → Walk g u u
  | snoc {s u v} : Walk g s u → v < g.order → g.adj u v = true → Walk g s v

def SimpleConnected (g : Graph) : Prop :=
  (∀ u < g.order, g.adj u u = false) ∧
  (∀ u < g.order, ∀ v < g.order, g.adj u v = g.adj v u) ∧
  ∃ root, root < g.order ∧ ∀ v < g.order, Walk g root v

theorem witness_simple_connected : SimpleConnected witness := by
  have root : 0 < witness.order := by
    rw [order_eq]
    omega

  have beqFalse (a b : Nat) (hab : a ≠ b) : (a == b) = false := by
    cases eq : (a == b) with
    | false => rfl
    | true => exact False.elim (hab (eq_of_beq eq))

  have toCore (u : Nat) (hu : u < 32) : Walk witness 0 u := by
    by_cases h : u = 0
    · subst u
      exact .refl root
    · apply Walk.snoc (.refl root)
      · rw [order_eq]
        omega
      · have zeroCore : (0 : Nat) < 32 := by omega
        simp only [witness, ite_eq_left zeroCore, ite_eq_left hu]
        change (!(0 == u)) = true
        rw [beqFalse 0 u (Ne.symm h)] <;> rfl

  have noLoops : ∀ u < witness.order, witness.adj u u = false := by
    intro u _
    by_cases hu : u < 32
    · simp [witness, hu]
    · simp only [witness, ite_eq_right hu]

  have symmetric :
      ∀ u < witness.order, ∀ v < witness.order,
        witness.adj u v = witness.adj v u := by
    intro u _ v _
    by_cases hu : u < 32
    · by_cases hv : v < 32
      · simp only [witness, ite_eq_left hu, ite_eq_left hv]
        by_cases huv : u = v
        · subst v
          rfl
        · change (!(u == v)) = (!(v == u))
          rw [beqFalse u v huv, beqFalse v u (Ne.symm huv)] <;> rfl
      · simp only [witness, ite_eq_left hu, ite_eq_right hv]
    · by_cases hv : v < 32
      · simp only [witness, ite_eq_right hu, ite_eq_left hv]
      · simp only [witness, ite_eq_right hu, ite_eq_right hv]

  have fromRoot : ∀ v < witness.order, Walk witness 0 v := by
    intro v hv
    by_cases h : v < 32
    · exact toCore v h
    · obtain ⟨a, b, hab, hb, decoded⟩ := page_endpoints v (by omega) hv
      have ha : a < 32 := by omega
      apply Walk.snoc (toCore a ha) hv
      simp only [witness, ite_eq_left ha, ite_eq_right h]
      unfold isSpoke
      rw [decoded]
      simp

  exact ⟨noLoops, symmetric, ⟨0, root, fromRoot⟩⟩

end GraphicKL.Vertices
