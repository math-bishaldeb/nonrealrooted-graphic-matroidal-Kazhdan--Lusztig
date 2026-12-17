import GraphicKL.Lifting
import GraphicKL.ComponentCode

namespace GraphicKL.GraphicFlats
open CompleteQuotients PartitionSums FlatConnectivity

/-- Oriented incidences of a set of undirected graph edges. Reachability
    accepts either orientation; a closed edge set contains both. -/
abbrev EdgeSet := Nat → Nat → Prop

def Ground (g : Graph) (u v : Nat) : Prop :=
  u < g.order ∧ v < g.order ∧ g.adj u v = true

inductive Reach (F : EdgeSet) (s : Nat) : Nat → Prop where
  | refl : Reach F s s
  | step {u v : Nat} : Reach F s u → (F u v ∨ F v u) → Reach F s v

theorem reach_edge {F : EdgeSet} {u v : Nat} (h : F u v) : Reach F u v :=
  .step .refl (Or.inl h)

theorem reach_trans {F : EdgeSet} {s u v : Nat} (a : Reach F s u) (b : Reach F u v) :
    Reach F s v := by
  induction b with
  | refl => exact a
  | step _ edge ih => exact .step ih edge

theorem reach_symm {F : EdgeSet} {u v : Nat} (a : Reach F u v) : Reach F v u := by
  induction a with
  | refl => exact .refl
  | step _ edge ih => exact reach_trans (.step .refl edge.symm) ih

theorem reach_equivalence (F : EdgeSet) : Equivalence (Reach F) :=
  ⟨fun _ => .refl,fun h => reach_symm h,fun a b => reach_trans a b⟩

/-- Graphic closure adds each ambient edge whose endpoints lie in the
    same component of the spanning subgraph. -/
def closure (g : Graph) (F : EdgeSet) : EdgeSet :=
  fun u v => Ground g u v ∧ Reach F u v

def Closed (g : Graph) (F : EdgeSet) : Prop := ∀ u v, F u v ↔ closure g F u v

def Supported (g : Graph) (F : EdgeSet) : Prop := ∀ u v, F u v → Ground g u v

theorem supported_closed {g : Graph} {F : EdgeSet} (flat : Closed g F) : Supported g F :=
  fun u v uv => ((flat u v).mp uv).1

theorem closure_extensive {g : Graph} {F : EdgeSet} (supp : Supported g F) {u v : Nat}
    (e : F u v) : closure g F u v := ⟨supp _ _ e,reach_edge e⟩

theorem reach_map {F H : EdgeSet} (map : ∀ x y, F x y → Reach H x y)
    {u v : Nat} (path : Reach F u v) : Reach H u v := by
  induction path with
  | refl => exact .refl
  | step _ e ih =>
    rcases e with e | e
    · exact reach_trans ih (map _ _ e)
    · exact reach_trans ih (reach_symm (map _ _ e))

theorem closure_closed (g : Graph) (F : EdgeSet) : Closed g (closure g F) := by
  intro u v
  constructor
  · intro e
    exact ⟨e.1,reach_edge e⟩
  · rintro ⟨ground,walk⟩
    exact ⟨ground,reach_map (F := closure g F) (H := F) (fun _ _ e => e.2) walk⟩

def internal (g : Graph) (p : List Nat) : EdgeSet :=
  fun u v => Ground g u v ∧ p[u]? = p[v]?

def AllConnected (g : Graph) (p : List Nat) : Prop :=
  ∀ b < blockCount p, connectedBlock g (members p b) = true

theorem mem_flat_iff (g : Graph) (p : List Nat) :
    p ∈ FlatSupport.flats g ↔
      p ∈ partitions g.order ∧ blockCount p < g.order ∧ AllConnected g p := by
  simp [FlatSupport.flats,AllConnected]

private theorem equal_on_reach {g : Graph} {p : List Nat} {u v : Nat}
    (path : Reach (internal g p) u v) : p[u]? = p[v]? := by
  induction path with
  | refl => rfl
  | step _ edge ih =>
    rcases edge with e|e
    · exact ih.trans e.2
    · exact ih.trans e.2.symm

theorem reach_internal_iff {g : Graph} (sym : FlatConnectivity.Symmetric g)
    {p : List Nat} (hp : p ∈ partitions g.order) (hc : AllConnected g p)
    {u v : Nat} (hu : u < g.order) (hv : v < g.order) :
    Reach (internal g p) u v ↔ p[u]? = p[v]? := by
  refine ⟨equal_on_reach,?_⟩
  intro eq
  have len := (valid _ _ hp).1
  have ub : u < p.length := by omega
  let b := p[u]
  have look : p[u]? = some b := by simp [b,ub]
  have um : u ∈ members p b := mem_members.mpr ⟨ub,look⟩
  have vm : v ∈ members p b := mem_members.mpr ⟨by omega,eq.symm.trans look⟩
  have cap := (ComposeFlats.count_le p _).mp (Nat.le_refl _) b (List.mem_of_getElem? look)
  have closed : ClosedOn g (members p b) (Reach (internal g p) u) := by
    intro x hx path y hy edge
    have mx := mem_members.mp hx
    have my := mem_members.mp hy
    exact .step path (Or.inl ⟨⟨by omega,by omega,edge⟩,mx.2.trans my.2.symm⟩)
  exact spreads_of_test sym (hc b cap) _ closed u um .refl v vm

theorem internal_closed {g : Graph} (sym : Symmetric g) {p : List Nat}
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) : Closed g (internal g p) := by
  intro u v
  constructor
  · exact fun e => ⟨e.1,reach_edge e⟩
  · exact fun e => ⟨e.1,(reach_internal_iff sym hp hc e.1.1 e.1.2.1).mp e.2⟩

/-- Canonical restricted-growth string of the components, numbered in
    order of first vertex. Defined for every spanning edge set. -/
noncomputable def components (g : Graph) (F : EdgeSet) : List Nat :=
  Classical.choose (ComponentCode.existsUnique_code g.order (Reach F) (reach_equivalence F))

theorem components_spec (g : Graph) (F : EdgeSet) :
    ComponentCode.Represents g.order (Reach F) (components g F) :=
  (Classical.choose_spec (ComponentCode.existsUnique_code g.order (Reach F)
    (reach_equivalence F))).1

theorem components_unique (g : Graph) (F : EdgeSet) (p : List Nat)
    (h : ComponentCode.Represents g.order (Reach F) p) : p = components g F :=
  (Classical.choose_spec (ComponentCode.existsUnique_code g.order (Reach F)
    (reach_equivalence F))).2 p h

theorem components_connected {g : Graph} (sym : Symmetric g) {F : EdgeSet}
    (supp : Supported g F) : AllConnected g (components g F) := by
  let p := components g F
  have code := components_spec g F
  have legal : p ∈ partitions g.order := code.1
  have repr : ∀ u < g.order, ∀ v < g.order, p[u]? = p[v]? ↔ Reach F u v := code.2
  have len := (valid _ _ legal).1
  intro b hb
  have occ := (valid _ _ legal).2.2 b hb
  obtain ⟨w,hw,label⟩ := List.mem_iff_getElem.mp occ
  have wm : w ∈ members p b := mem_members.mpr ⟨hw,by simp [hw,label]⟩
  have nd : (members p b).Nodup := by unfold members; exact List.nodup_range.filter _
  apply test_of_spreads nd (by intro e; simp [e] at wm)
  intro P stable x hx px y hy
  have xm := mem_members.mp hx
  have ym := mem_members.mp hy
  have path := (repr x (by omega) y (by omega)).mp (xm.2.trans ym.2.symm)
  have traverse {z : Nat} (h : Reach F x z) : z ∈ members p b ∧ P z := by
    induction h with
    | refl => exact ⟨hx,px⟩
    | @step u v prior e ih =>
      have ground : Ground g u v := by
        rcases e with edge|edge
        · exact supp _ _ edge
        · obtain ⟨vv,uu,adj⟩ := supp _ _ edge
          exact ⟨uu,vv,(sym v u) ▸ adj⟩
      have eq := (repr x (by omega) v ground.2.1).mpr (.step prior e)
      have member : v ∈ members p b := mem_members.mpr
        ⟨by have := ground.2.1; omega,eq.symm.trans xm.2⟩
      exact ⟨member,stable u ih.1 ih.2 v member ground.2.2⟩
  exact (traverse path).2

theorem components_internal {g : Graph} (sym : Symmetric g) {p : List Nat}
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) :
    components g (internal g p) = p := by
  symm
  apply components_unique
  exact ⟨hp,fun _ hu _ hv => (reach_internal_iff sym hp hc hu hv).symm⟩

theorem internal_components (g : Graph) (F : EdgeSet) :
    internal g (components g F) = closure g F := by
  funext u v
  apply propext
  constructor
  · rintro ⟨e,eq⟩
    exact ⟨e,((components_spec g F).2 u e.1 v e.2.1).mp eq⟩
  · rintro ⟨e,path⟩
    exact ⟨e,((components_spec g F).2 u e.1 v e.2.1).mpr path⟩

/-- The graphic rank formula |V| minus the number of spanning components. -/
noncomputable def edgeRank (g : Graph) (F : EdgeSet) : Nat :=
  g.order - blockCount (components g F)

theorem rank_internal {g : Graph} (sym : Symmetric g) {p : List Nat}
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) :
    edgeRank g (internal g p) = g.order - blockCount p := by
  unfold edgeRank
  rw [components_internal sym hp hc]

/-- Each positive-rank graphic flat corresponds to exactly one entry in
    the proper-partition list, and conversely. -/
theorem proper_flat_correspondence (g : Graph) (sym : Symmetric g) (F : EdgeSet) :
    (Closed g F ∧ 0 < edgeRank g F) ↔
      ∃ p, (p ∈ FlatSupport.flats g ∧ internal g p = F) ∧
        ∀ q, (q ∈ FlatSupport.flats g ∧ internal g q = F) → q = p := by
  constructor
  · rintro ⟨flat,pos⟩
    let p := components g F
    have leg := (components_spec g F).1
    have card : blockCount p < g.order := by change 0 < g.order - blockCount p at pos; omega
    have con := components_connected sym (supported_closed flat)
    have restore : internal g p = F := by
      rw [show internal g p = closure g F from internal_components g F]
      funext u v
      exact propext (flat u v).symm
    refine ⟨p,⟨(mem_flat_iff _ _).mpr ⟨leg,card,con⟩,restore⟩,?_⟩
    rintro q ⟨hq,eq⟩
    obtain ⟨ok,_,c⟩ := (mem_flat_iff _ _).mp hq
    change q = components g F
    rw [← eq,components_internal sym ok c]
  · rintro ⟨p,⟨hp,rfl⟩,_⟩
    obtain ⟨ok,lt,con⟩ := (mem_flat_iff _ _).mp hp
    exact ⟨internal_closed sym ok con,by rw [rank_internal sym ok con]; omega⟩

/-- The graph enumerator induces an exhaustive finite list of positive-rank
    closed edge sets. No decidable equality on function-valued sets is needed. -/
def properClosures (g : Graph) : List EdgeSet := (FlatSupport.flats g).map (internal g)

theorem mem_properClosures {g : Graph} (sym : Symmetric g) {F : EdgeSet} :
    F ∈ properClosures g ↔ Closed g F ∧ 0 < edgeRank g F := by
  constructor
  · intro h
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
    obtain ⟨legal,small,connected⟩ := (mem_flat_iff g p).mp hp
    rw [← eq]
    exact ⟨internal_closed sym legal connected,by rw [rank_internal sym legal connected]; omega⟩
  · intro flat
    obtain ⟨p,ok,_⟩ := (proper_flat_correspondence g sym F).mp flat
    exact List.mem_map.mpr ⟨p,ok.1,ok.2⟩

theorem properClosures_nodup {g : Graph} (sym : Symmetric g) :
    (properClosures g).Nodup := by
  have nd : (FlatSupport.flats g).Nodup := (Lifting.distinct_codes g.order).filter _
  have aux (xs : List (List Nat)) (distinct : xs.Nodup)
      (sub : ∀ p ∈ xs, p ∈ FlatSupport.flats g) : (xs.map (internal g)).Nodup := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have pd := List.nodup_cons.mp distinct
      have pf := (mem_flat_iff g p).mp (sub p (by simp))
      apply List.nodup_cons.mpr
      refine ⟨?_,ih pd.2 (fun q hq => sub q (by simp [hq]))⟩
      intro h
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
      have qf := (mem_flat_iff g q).mp (sub q (by simp [hq]))
      have same := congrArg (components g) eq
      rw [components_internal sym qf.1 qf.2.2,components_internal sym pf.1 pf.2.2] at same
      exact pd.1 (same ▸ hq)
  exact aux _ nd (fun _ h => h)

end GraphicKL.GraphicFlats
