import GraphicKL.GraphicFlats
import GraphicKL.Palindromic

namespace GraphicKL.GraphicContraction

open GraphicFlats FlatConnectivity PartitionSums CompleteQuotients

def label (p : List Nat) (v : Nat) := p[v]?.getD 0

private theorem entry {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    {v : Nat} (hv : v < g.order) : p[v]? = some (label p v) := by
  have h : v < p.length := by rw [(valid _ _ hp).1]; exact hv
  simp [label,h]

private theorem label_bound {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    {v : Nat} (hv : v < g.order) : label p v < blockCount p :=
  (ComposeFlats.count_le p _).mp (Nat.le_refl _) _ (List.mem_of_getElem? (entry hp hv))

private theorem member_iff {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    (v i : Nat) : v ∈ members p i ↔ v < g.order ∧ label p v = i := by
  rw [mem_members,(valid _ _ hp).1]
  constructor
  · rintro ⟨hv,he⟩
    exact ⟨hv,Option.some.inj ((entry hp hv).symm.trans he)⟩
  · rintro ⟨hv,he⟩
    exact ⟨hv,he ▸ entry hp hv⟩

private theorem representative {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    {i : Nat} (hi : i < blockCount p) : ∃ v < g.order, label p v = i := by
  obtain ⟨v,hv,eq⟩ := List.mem_iff_getElem.mp ((valid _ _ hp).2.2 i hi)
  exact ⟨v,by simpa only [← (valid _ _ hp).1] using hv,by simp [label,hv,eq]⟩

/-- Edges kept on the original ground set after contracting the internal edges. -/
def crossing (g : Graph) (p : List Nat) (x y : Nat) : Prop :=
  Ground g x y ∧ label p x ≠ label p y

/-- The direct image suppresses parallel edges with the same endpoint classes. -/
def edgeImage (g : Graph) (p : List Nat) (S : EdgeSet) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Ground g x y ∧ label p x = i ∧ label p y = j ∧ S x y

def edgePreimage (g : Graph) (p : List Nat) (T : EdgeSet) (x y : Nat) : Prop :=
  crossing g p x y ∧ T (label p x) (label p y)

def joined (g : Graph) (p : List Nat) (S : EdgeSet) (x y : Nat) : Prop :=
  internal g p x y ∨ (Ground g x y ∧ S x y)

theorem quotient_ground {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    (i j : Nat) : Ground (quotient g p) i j ↔
      i ≠ j ∧ ∃ x y, Ground g x y ∧ label p x = i ∧ label p y = j := by
  constructor
  · rintro ⟨_,_,e⟩
    simp only [quotient,Bool.and_eq_true,bne_iff_ne,List.any_eq_true] at e
    obtain ⟨ij,x,hx,y,hy,xy⟩ := e
    obtain ⟨xb,xi⟩ := (member_iff hp x i).mp hx
    obtain ⟨yb,yj⟩ := (member_iff hp y j).mp hy
    exact ⟨ij,x,y,⟨xb,yb,xy⟩,xi,yj⟩
  · rintro ⟨ij,x,y,e,xi,yj⟩
    have xb := label_bound hp e.1
    have yb := label_bound hp e.2.1
    refine ⟨xi ▸ xb,yj ▸ yb,?_⟩
    simp only [quotient,Bool.and_eq_true,bne_iff_ne,List.any_eq_true]
    exact ⟨ij,x,(member_iff hp x i).mpr ⟨e.1,xi⟩,
      y,(member_iff hp y j).mpr ⟨e.2.1,yj⟩,e.2.2⟩

private theorem reach_mono {F H : EdgeSet} (sub : ∀ x y, F x y → H x y)
    {s t : Nat} (path : Reach F s t) : Reach H s t := by
  induction path with
  | refl => exact .refl
  | step _ e ih =>
    exact .step ih (e.elim (fun h => Or.inl (sub _ _ h)) (fun h => Or.inr (sub _ _ h)))

private theorem forward {g : Graph} {p : List Nat}
    (S : EdgeSet) {x y : Nat} (walk : Reach (joined g p S) x y) :
    Reach (edgeImage g p S) (label p x) (label p y) := by
  have step {u v : Nat} (e : joined g p S u v) :
      label p u = label p v ∨ edgeImage g p S (label p u) (label p v) := by
    rcases e with same | ⟨edge,selected⟩
    · exact Or.inl (congrArg (fun a : Option Nat => a.getD 0) same.2)
    · by_cases eq : label p u = label p v
      · exact Or.inl eq
      · exact Or.inr ⟨eq,u,v,edge,rfl,rfl,selected⟩
  induction walk with
  | refl => exact .refl
  | step _ e ih =>
    rcases e with uv|vu
    · rcases step uv with eq|edge
      · exact eq ▸ ih
      · exact .step ih (.inl edge)
    · rcases step vu with eq|edge
      · exact eq.symm ▸ ih
      · exact .step ih (.inr edge)

private theorem fiber_path {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) (S : EdgeSet)
    {x y : Nat} (hx : x < g.order) (hy : y < g.order) (eq : label p x = label p y) :
    Reach (joined g p S) x y := by
  apply reach_mono (fun _ _ h => Or.inl h)
  apply (reach_internal_iff sym hp hc hx hy).mpr
  rw [entry hp hx,entry hp hy,eq]

private theorem backward {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) (S : EdgeSet)
    {i j : Nat} (w : Reach (edgeImage g p S) i j)
    {x y : Nat} (hx : x < g.order) (hy : y < g.order)
    (xi : label p x=i) (yj : label p y=j) : Reach (joined g p S) x y := by
  induction w generalizing y with
  | refl => exact fiber_path sym hp hc S hx hy (xi.trans yj.symm)
  | step _ e ih =>
    rcases e with fwd|rev
    · obtain ⟨_,u,v,edge,ua,vb,selected⟩ := fwd
      have toU := ih edge.1 ua
      have toV : Reach (joined g p S) x v := .step toU (.inl (.inr ⟨edge,selected⟩))
      exact reach_trans toV (fiber_path sym hp hc S edge.2.1 hy (vb.trans yj.symm))
    · obtain ⟨_,u,v,edge,ub,va,selected⟩ := rev
      have toV := ih edge.2.1 va
      have toU : Reach (joined g p S) x u := .step toV (.inr (.inr ⟨edge,selected⟩))
      exact reach_trans toU (fiber_path sym hp hc S edge.1 hy (ub.trans yj.symm))

/-- Contracting a connected internal edge set and removing parallel copies
    gives exactly the same reachability for every choice of remaining edges. -/
theorem contraction_paths {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) (S : EdgeSet)
    {x y : Nat} (hx : x < g.order) (hy : y < g.order) :
    Reach (joined g p S) x y ↔ Reach (edgeImage g p S) (label p x) (label p y) :=
  ⟨forward S,fun h => backward sym hp hc S h hx hy rfl rfl⟩

/-- The graphic contraction closure uses the restriction to the remaining
    ground set of the original closure after adjoining all internal edges. -/
def contractedClosure (g : Graph) (p : List Nat) (S : EdgeSet) (x y : Nat) : Prop :=
  crossing g p x y ∧ Reach (joined g p S) x y

def ContractedFlat (g : Graph) (p : List Nat) (S : EdgeSet) : Prop :=
  ∀ x y, S x y ↔ contractedClosure g p S x y

theorem closure_transport {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) (S : EdgeSet) (x y : Nat) :
    contractedClosure g p S x y ↔
      edgePreimage g p (closure (quotient g p) (edgeImage g p S)) x y := by
  constructor
  · rintro ⟨e,w⟩
    exact ⟨e,(quotient_ground hp _ _).mpr ⟨e.2,x,y,e.1,rfl,rfl⟩,
      (contraction_paths sym hp hc S e.1.1 e.1.2.1).mp w⟩
  · rintro ⟨e,_,w⟩
    exact ⟨e,(contraction_paths sym hp hc S e.1.1 e.1.2.1).mpr w⟩

private theorem image_ground {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    {S : EdgeSet} {i j : Nat} (h : edgeImage g p S i j) : Ground (quotient g p) i j := by
  obtain ⟨ne,x,y,ground,xi,yj,_⟩ := h
  exact (quotient_ground hp _ _).mpr ⟨ne,x,y,ground,xi,yj⟩

private theorem image_preimage {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    {T : EdgeSet} (ok : ∀ i j, T i j → Ground (quotient g p) i j) :
    edgeImage g p (edgePreimage g p T) = T := by
  funext i j
  apply propext
  constructor
  · rintro ⟨_,x,y,_,xi,yj,_,accept⟩
    simpa only [xi,yj] using accept
  · intro t
    obtain ⟨ij,x,y,gnd,xi,yj⟩ := (quotient_ground hp _ _).mp (ok _ _ t)
    have outside : crossing g p x y := ⟨gnd,by simpa only [xi,yj] using ij⟩
    exact ⟨ij,x,y,gnd,xi,yj,outside,by simpa only [xi,yj] using t⟩

private theorem preimage_image {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p)
    {S : EdgeSet} (closed : ContractedFlat g p S) : edgePreimage g p (edgeImage g p S) = S := by
  funext x y
  apply propext
  constructor
  · rintro ⟨e,h⟩
    apply (closed x y).mpr
    exact ⟨e,(contraction_paths sym hp hc S e.1.1 e.1.2.1).mpr (.step .refl (.inl h))⟩
  · intro h
    have e := ((closed x y).mp h).1
    exact ⟨e,e.2,x,y,e.1,rfl,rfl,h⟩

theorem preimage_closed {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p)
    {T : EdgeSet} (closed : Closed (quotient g p) T) : ContractedFlat g p (edgePreimage g p T) := by
  have eq := image_preimage hp (fun x y h => ((closed x y).mp h).1)
  intro x y
  rw [closure_transport sym hp hc,eq]
  change (_ ∧ T _ _) ↔ (_ ∧ closure _ T _ _)
  exact and_congr_right (fun _ => closed _ _)

theorem image_closed {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p)
    {S : EdgeSet} (closed : ContractedFlat g p S) : Closed (quotient g p) (edgeImage g p S) := by
  intro i j
  constructor
  · intro h
    exact ⟨image_ground hp h,.step .refl (.inl h)⟩
  · rintro ⟨gnd,w⟩
    obtain ⟨ij,x,y,e,xi,yj⟩ := (quotient_ground hp _ _).mp gnd
    have cross : crossing g p x y := ⟨e,by simpa only [xi,yj] using ij⟩
    have walk := backward sym hp hc S w e.1 e.2.1 xi yj
    exact ⟨ij,x,y,e,xi,yj,(closed x y).mpr ⟨cross,walk⟩⟩

/-- The image and inverse image are inverse operations on closed edge sets.
    Inclusion is preserved in both directions. -/
theorem flat_correspondence {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) :
    (∀ S, ContractedFlat g p S → Closed (quotient g p) (edgeImage g p S) ∧
      edgePreimage g p (edgeImage g p S) = S) ∧
    (∀ T, Closed (quotient g p) T → ContractedFlat g p (edgePreimage g p T) ∧
      edgeImage g p (edgePreimage g p T) = T) ∧
    (∀ S T : EdgeSet, (∀ x y, S x y → T x y) →
      ∀ i j, edgeImage g p S i j → edgeImage g p T i j) ∧
    (∀ S T : EdgeSet, (∀ i j, S i j → T i j) →
      ∀ x y, edgePreimage g p S x y → edgePreimage g p T x y) := by
  refine ⟨fun _ h => ⟨image_closed sym hp hc h,preimage_image sym hp hc h⟩,
    fun _ h => ⟨preimage_closed sym hp hc h,image_preimage hp (fun i j t => ((h i j).mp t).1)⟩,
    ?_,?_⟩
  · rintro S T sub i j ⟨ij,x,y,e,xi,yj,s⟩
    exact ⟨ij,x,y,e,xi,yj,sub _ _ s⟩
  · rintro S T sub x y ⟨cross,s⟩
    exact ⟨cross,sub _ _ s⟩

/-- Delete the contracted ground elements from a flat containing them. -/
def outsidePart (g : Graph) (p : List Nat) (U : EdgeSet) : EdgeSet :=
  fun x y => crossing g p x y ∧ U x y

private theorem lookup_same {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    {x y : Nat} (e : Ground g x y) :
    label p x = label p y ↔ p[x]? = p[y]? := by
  rw [entry hp e.1,entry hp e.2.1,Option.some.injEq]

theorem contractFlat_join_closed {g : Graph} {p : List Nat}
    (hp : p ∈ partitions g.order) {S : EdgeSet} (hs : ContractedFlat g p S) :
    Closed g (joined g p S) := by
  intro x y
  constructor
  · intro h
    exact ⟨h.elim (fun inside => inside.1) (fun outside => outside.1),reach_edge h⟩
  · rintro ⟨e,path⟩
    by_cases inBlock : label p x = label p y
    · exact Or.inl ⟨e,(lookup_same hp e).mp inBlock⟩
    · exact Or.inr ⟨e,(hs x y).mpr ⟨⟨e,inBlock⟩,path⟩⟩

private theorem restore_upper {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    {U : EdgeSet} (closed : Closed g U) (contains : ∀ x y, internal g p x y → U x y) :
    joined g p (outsidePart g p U) = U := by
  funext x y
  apply propext
  constructor
  · rintro (internalEdge | ⟨_,_,selected⟩)
    · exact contains x y internalEdge
    · exact selected
  · intro edge
    have e := supported_closed closed x y edge
    by_cases same : label p x = label p y
    · exact Or.inl ⟨e,(lookup_same hp e).mp same⟩
    · exact Or.inr ⟨e,⟨e,same⟩,edge⟩

private theorem restore_outside {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    {S : EdgeSet} (closed : ContractedFlat g p S) :
    outsidePart g p (joined g p S) = S := by
  funext x y
  apply propext
  constructor
  · rintro ⟨⟨_,ne⟩,inside|outside⟩
    · exact False.elim (ne ((lookup_same hp inside.1).mpr inside.2))
    · exact outside.2
  · intro edge
    have e := ((closed _ _).mp edge).1
    exact ⟨e,Or.inr ⟨e.1,edge⟩⟩

theorem upper_interval {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order) :
    (∀ U, Closed g U → (∀ x y, internal g p x y → U x y) →
      ContractedFlat g p (outsidePart g p U) ∧ joined g p (outsidePart g p U) = U) ∧
    (∀ S, ContractedFlat g p S → Closed g (joined g p S) ∧
      (∀ x y, internal g p x y → joined g p S x y) ∧ outsidePart g p (joined g p S) = S) := by
  constructor
  · intro U closed contains
    have eq := restore_upper hp closed contains
    refine ⟨?_,eq⟩
    intro x y
    change (crossing g p x y ∧ U x y) ↔
      crossing g p x y ∧ Reach (joined g p (outsidePart g p U)) x y
    rw [eq]
    constructor
    · exact fun ⟨e,uv⟩ => ⟨e,reach_edge uv⟩
    · exact fun ⟨e,path⟩ => ⟨e,(closed x y).mpr ⟨e.1,path⟩⟩
  · intro S closed
    exact ⟨contractFlat_join_closed hp closed,fun _ _ h => Or.inl h,restore_outside hp closed⟩

theorem rank_shift_adds {g : Graph} {p q : List Nat}
    (hp : p ∈ partitions g.order) (hq : q ∈ partitions (blockCount p)) :
    (g.order-blockCount p) + ((quotient g p).order-blockCount q) =
      g.order-blockCount (ComposeFlats.fuse p q) := by
  have bp := (valid _ _ hp).2.1
  have bq := (valid _ _ hq).2.1
  have eq : blockCount q = blockCount (ComposeFlats.fuse p q) :=
    congrArg Graph.order (ComposeFlats.quotient_agrees hp (valid _ _ hq).1)
  change g.order - blockCount p + (blockCount p - blockCount q) =
    g.order - blockCount (ComposeFlats.fuse p q)
  rw [← eq]
  exact Nat.sub_add_sub_cancel bp bq


private theorem fused_lookup {g : Graph} {p q : List Nat}
    (hp : p ∈ partitions g.order) (hq : q ∈ partitions (blockCount p))
    {v : Nat} (hv : v < g.order) :
    (ComposeFlats.fuse p q)[v]? = q[label p v]? := by
  have e := entry hp hv
  have iq : label p v < q.length := by
    rw [(valid _ _ hq).1]
    exact label_bound hp hv
  simp [ComposeFlats.fuse,List.getElem?_map,e,iq]

/-- Component labels after adjoining the contracted flat are obtained by
    composition with the component labels of the image edge set. -/
theorem components_after_contraction {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) (S : EdgeSet) :
    components g (joined g p S) =
      ComposeFlats.fuse p (components (quotient g p) (edgeImage g p S)) := by
  let T := edgeImage g p S
  let q := components (quotient g p) T
  have spec := components_spec (quotient g p) T
  have legal : q ∈ partitions (blockCount p) := spec.1
  symm
  apply components_unique
  refine ⟨Lifting.fuse_code _ hp legal,?_⟩
  intro u hu v hv
  rw [fused_lookup hp legal hu,fused_lookup hp legal hv]
  exact (spec.2 (label p u) (label_bound hp hu) (label p v) (label_bound hp hv)).trans
    (contraction_paths sym hp hc S hu hv).symm

/-- Rank of a contraction on any selection of edges. The right side uses
    the simplified quotient, so this also proves the preservation of rank
    after suppressing all parallel copies. -/
theorem contraction_rank {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) (S : EdgeSet) :
    edgeRank g (internal g p) + edgeRank (quotient g p) (edgeImage g p S) =
      edgeRank g (joined g p S) := by
  rw [rank_internal sym hp hc]
  simp only [edgeRank]
  rw [components_after_contraction sym hp hc]
  exact rank_shift_adds hp (components_spec (quotient g p) (edgeImage g p S)).1

/-- On the upper interval above the contracted flat the rank of each image
    flat is the original rank minus the rank of the contracted flat. -/
theorem upper_rank {g : Graph} {p : List Nat} (sym : Symmetric g)
    (hp : p ∈ partitions g.order) (hc : AllConnected g p) {U : EdgeSet}
    (closed : Closed g U) (contains : ∀ x y, internal g p x y → U x y) :
    edgeRank (quotient g p) (edgeImage g p (outsidePart g p U)) =
      edgeRank g U - edgeRank g (internal g p) := by
  have h := contraction_rank sym hp hc (outsidePart g p U)
  rw [restore_upper hp closed contains] at h
  rw [← h, Nat.add_sub_cancel_left]

private theorem walk_ground {g : Graph} {s t : Nat} (w : Vertices.Walk g s t) :
    Reach (Ground g) s t ∧ t < g.order := by
  induction w with
  | refl h => exact ⟨.refl,h⟩
  | snoc _ hv e ih => exact ⟨.step ih.1 (.inl ⟨ih.2,hv,e⟩),hv⟩

/-- The spanning ground edge set of a connected graph has one component. -/
theorem ground_rank {g : Graph} (connected : Vertices.SimpleConnected g) :
    edgeRank g (Ground g) = g.order-1 := by
  obtain ⟨_,_,r,hr,paths⟩ := connected
  let p := components g (Ground g)
  have spec := components_spec g (Ground g)
  have hp : p ∈ partitions g.order := spec.1
  have positive : 0 < blockCount p :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (label_bound hp hr)
  have atMostOne : blockCount p ≤ 1 := by
    by_cases le : blockCount p ≤ 1
    · exact le
    · have two : 1 < blockCount p := Nat.not_le.mp le
      obtain ⟨x, hx, zero⟩ := representative hp (i := 0) positive
      obtain ⟨y, hy, one⟩ := representative hp (i := 1) two
      have path := reach_trans (reach_symm (walk_ground (paths x hx)).1)
        (walk_ground (paths y hy)).1
      have entries := (spec.2 x hx y hy).mpr path
      have same : label p x = label p y :=
        congrArg (fun a : Option Nat => a.getD 0) entries
      exact False.elim (Nat.zero_ne_one (zero.symm.trans (same.trans one)))
  have count : blockCount p = 1 := Nat.le_antisymm atMostOne (Nat.succ_le_of_lt positive)
  change g.order - blockCount p = g.order - 1
  rw [count]

private theorem project_walk {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    {s t : Nat} (w : Vertices.Walk g s t) :
    Vertices.Walk (quotient g p) (label p s) (label p t) ∧ t < g.order := by
  induction w with
  | refl h => exact ⟨.refl (label_bound hp h),h⟩
  | @snoc u v _ hv edge ih =>
    refine ⟨?_,hv⟩
    by_cases same : label p u = label p v
    · exact same ▸ ih.1
    · have e := (quotient_ground hp _ _).mpr ⟨same,u,v,⟨ih.2,hv,edge⟩,rfl,rfl⟩
      exact .snoc ih.1 e.2.1 e.2.2

theorem quotient_connected {g : Graph} {p : List Nat} (hp : p ∈ partitions g.order)
    (connected : Vertices.SimpleConnected g) : Vertices.SimpleConnected (quotient g p) := by
  obtain ⟨_,gs,r,hr,paths⟩ := connected
  refine ⟨fun u _ => by simp [quotient],?_,label p r,label_bound hp hr,?_⟩
  · intro a ha b hb
    have flip {i j : Nat} (ii : i < (quotient g p).order) (jj : j < (quotient g p).order)
        (ij : (quotient g p).adj i j = true) : (quotient g p).adj j i = true := by
      obtain ⟨ne,x,y,e,xi,yj⟩ := (quotient_ground hp _ _).mp ⟨ii,jj,ij⟩
      have rev : Ground g y x := ⟨e.2.1,e.1,(gs x e.1 y e.2.1) ▸ e.2.2⟩
      exact ((quotient_ground hp _ _).mpr ⟨ne.symm,y,x,rev,yj,xi⟩).2.2
    cases ab : (quotient g p).adj a b with
    | false =>
      cases ba : (quotient g p).adj b a with
      | false => rfl
      | true => exact ab.symm.trans (flip hb ha ba)
    | true =>
      cases ba : (quotient g p).adj b a with
      | false => exact (flip ha hb ab).symm.trans ba
      | true => rfl
  · intro b hb
    obtain ⟨v,hv,vb⟩ := representative hp hb
    exact vb ▸ (project_walk hp (paths v hv)).1

theorem descendant_connected {root g : Graph} (h : Palindromic.Below root g)
    (c : Vertices.SimpleConnected root) : Vertices.SimpleConnected g := by
  induction h with
  | top => exact c
  | contract _ hp ih => exact quotient_connected (List.mem_filter.mp hp).1 ih

theorem descendant_symmetric {root g : Graph} (h : Palindromic.Below root g)
    (s : Symmetric root) : Symmetric g := by
  induction h with
  | top => exact s
  | contract _ _ ih => exact quotient_symmetric ih _

end GraphicKL.GraphicContraction
