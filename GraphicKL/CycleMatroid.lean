import GraphicKL.GraphicFlats

namespace GraphicKL.CycleMatroid
open GraphicFlats

/-- A finite matroid given by its closure operator on subsets of its ground type. -/
structure FiniteClosureMatroid (E : Type) where
  elements : List E
  complete : ∀ e : E, e ∈ elements
  cl : (E → Prop) → E → Prop
  extensive : ∀ S e, S e → cl S e
  monotone : ∀ S T, (∀ e, S e → T e) → ∀ e, cl S e → cl T e
  idempotent : ∀ S e, cl (cl S) e ↔ cl S e
  exchange : ∀ S e f, cl (fun x => S x ∨ x=e) f → ¬cl S f →
    cl (fun x => S x ∨ x=f) e

def orderedEdges (g : Graph) : List Edge :=
  (List.range g.order).flatMap fun u =>
    ((List.range g.order).filter (fun v => decide (u<v) && g.adj u v)).map fun v => (u,v)

theorem edge_mem (g : Graph) (u v : Nat) :
    (u,v) ∈ orderedEdges g ↔ u<v ∧ Ground g u v := by
  constructor
  · intro h
    obtain ⟨s,hs,m⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp m
    have su : s = u := congrArg Prod.fst eq
    have tv : t = v := congrArg Prod.snd eq
    rw [← su,← tv]
    obtain ⟨tbound,test⟩ := List.mem_filter.mp ht
    have facts : s<t ∧ g.adj s t=true := by simpa using test
    exact ⟨facts.1,List.mem_range.mp hs,List.mem_range.mp tbound,facts.2⟩
  · rintro ⟨lt,hu,hv,adj⟩
    exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hu,List.mem_map.mpr
      ⟨v,List.mem_filter.mpr ⟨List.mem_range.mpr hv,by simp [lt,adj]⟩,rfl⟩⟩

abbrev GroundEdge (g : Graph) := {p : Edge // p ∈ orderedEdges g}
abbrev EdgeSubset (g : Graph) := GroundEdge g → Prop

def ends {g : Graph} (e : GroundEdge g) (u v : Nat) :=
  (u=e.val.1 ∧ v=e.val.2) ∨ (u=e.val.2 ∧ v=e.val.1)

def incidence {g : Graph} (S : EdgeSubset g) : EdgeSet :=
  fun u v => ∃ e, S e ∧ ends e u v

def close {g : Graph} (S : EdgeSubset g) (e : GroundEdge g) :=
  Reach (incidence S) e.val.1 e.val.2

theorem incidence_at {g : Graph} (S : EdgeSubset g) (e : GroundEdge g) :
    incidence S e.val.1 e.val.2 ↔ S e := by
  constructor
  · rintro ⟨d, hd, hdir⟩
    rcases hdir with ⟨u, v⟩ | ⟨u, v⟩
    · have eq : e = d := Subtype.ext (Prod.ext u v)
      exact eq.symm ▸ hd
    · have he : e.val.1 < e.val.2 := ((edge_mem g _ _).mp e.property).1
      have hd' : d.val.1 < d.val.2 := ((edge_mem g _ _).mp d.property).1
      have reversed : e.val.2 < e.val.1 := by
        rw [v, u]
        exact hd'
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans he reversed))
  · intro h
    exact ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩

theorem subset_close {g : Graph} (S : EdgeSubset g) (e : GroundEdge g) :
    S e → close S e := fun h => reach_edge ((incidence_at S e).mpr h)

theorem close_mono {g : Graph} {S T : EdgeSubset g} (le : ∀ e, S e → T e)
    {x y : Nat} (p : Reach (incidence S) x y) : Reach (incidence T) x y :=
  reach_map (F := incidence S) (H := incidence T)
    (fun _ _ ⟨d,hd,he⟩ => reach_edge ⟨d,le d hd,he⟩) p

theorem close_idem {g : Graph} (S : EdgeSubset g) (e : GroundEdge g) :
    close (close S) e ↔ close S e := by
  refine ⟨?_,subset_close (close S) e⟩
  intro h
  apply reach_map (F := incidence (close S)) (H := incidence S) _ h
  rintro u v ⟨d,hd,hdir⟩
  rcases hdir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hd
  · exact reach_symm hd

def Via (F : EdgeSet) (a b x y : Nat) :=
  Reach F x y ∨ (Reach F x a ∧ Reach F b y) ∨ (Reach F x b ∧ Reach F a y)

private theorem cross {F : EdgeSet} {a b x y : Nat}
    (left : Reach F x a ∨ Reach F x b) (right : y=a ∨ y=b) : Via F a b x y := by
  rcases left with h|h <;> rcases right with rfl|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h,.refl⟩)
  · exact Or.inr (Or.inr ⟨h,.refl⟩)
  · exact Or.inl h

theorem reach_insert {g : Graph} {S : EdgeSubset g} (e : GroundEdge g) {x y : Nat}
    (p : Reach (incidence (fun d => S d ∨ d=e)) x y) :
    Via (incidence S) e.val.1 e.val.2 x y := by
  let F := incidence S
  have advance {u v} (old : Via F e.val.1 e.val.2 x u)
      (step : Reach F u v) : Via F e.val.1 e.val.2 x v := by
    rcases old with h|⟨l,r⟩|⟨l,r⟩
    · exact Or.inl (reach_trans h step)
    · exact Or.inr (Or.inl ⟨l,reach_trans r step⟩)
    · exact Or.inr (Or.inr ⟨l,reach_trans r step⟩)
  have bridge {u v} (old : Via F e.val.1 e.val.2 x u) (ends' : ends e u v) :
      Via F e.val.1 e.val.2 x v := by
    rcases ends' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply cross _ (Or.inr rfl)
      rcases old with h|⟨l,_⟩|⟨l,_⟩
      · exact Or.inl h
      · exact Or.inl l
      · exact Or.inr l
    · apply cross _ (Or.inl rfl)
      rcases old with h|⟨l,_⟩|⟨l,_⟩
      · exact Or.inr h
      · exact Or.inl l
      · exact Or.inr l
  induction p with
  | refl => exact Or.inl .refl
  | step _ next ih =>
    rcases next with ⟨d,sd,dir⟩|⟨d,sd,dir⟩
    · rcases sd with old|rfl
      · exact advance ih (reach_edge ⟨d,old,dir⟩)
      · exact bridge ih dir
    · rcases sd with old|rfl
      · exact advance ih (reach_symm (reach_edge ⟨d,old,dir⟩))
      · exact bridge ih (by rcases dir with ⟨a,b⟩|⟨a,b⟩
                            · exact Or.inr ⟨b,a⟩
                            · exact Or.inl ⟨b,a⟩)

theorem close_exchange {g : Graph} (S : EdgeSubset g) (e f : GroundEdge g)
    (p : close (fun d => S d ∨ d=e) f) (fresh : ¬close S f) :
    close (fun d => S d ∨ d=f) e := by
  let T := fun d => S d ∨ d=f
  have lift {u v : Nat} (h : Reach (incidence S) u v) : Reach (incidence T) u v :=
    close_mono (fun _ hd => Or.inl hd) h
  have link : close T f := subset_close T f (Or.inr rfl)
  rcases reach_insert e p with old|⟨a,b⟩|⟨b,a⟩
  · exact False.elim (fresh old)
  · exact reach_trans (reach_symm (lift a)) (reach_trans link (reach_symm (lift b)))
  · exact reach_trans (lift a) (reach_trans (reach_symm link) (lift b))

/-- The finite graphic matroid, presented by the closure axioms on undirected edges. -/
def cycleMatroid (g : Graph) : FiniteClosureMatroid (GroundEdge g) where
  elements := (orderedEdges g).attach
  complete := by intro e; simp
  cl := close
  extensive := subset_close
  monotone := fun _ _ le _ h => close_mono le h
  idempotent := close_idem
  exchange := close_exchange

abbrev witnessMatroid := cycleMatroid witness

/-- On ground edges the closure is exactly the spanning-subgraph component criterion. -/
theorem closure_criterion (g : Graph) (S : EdgeSubset g) (e : GroundEdge g) :
    (cycleMatroid g).cl S e ↔ closure g (incidence S) e.val.1 e.val.2 := by
  have he := ((edge_mem g _ _).mp e.property).2
  exact ⟨fun h => ⟨he,h⟩,fun h => h.2⟩

end GraphicKL.CycleMatroid
