import GraphicKL.OrderedFlatBridge

namespace GraphicKL.GraphicRank
open CycleMatroid OrderedFlatBridge GraphicFlats
open PartitionSums

private noncomputable def code {g : Graph} (S : EdgeSubset g) := components g (incidence S)
private def readLabel (p : List Nat) (v : Nat) := p[v]?.getD 0
private noncomputable def rep (n : Nat) (p : List Nat) (i : Nat) : Nat := by
  classical
  exact if h : ∃ v < n, readLabel p v=i then Classical.choose h else 0

private theorem lookup {n : Nat} {p : List Nat} (hp : p ∈ partitions n) {v : Nat} (hv : v<n) :
    p[v]? = some (readLabel p v) := by
  have h : v < p.length := by rw [(valid _ _ hp).1]; exact hv
  simp [readLabel,h]

private theorem bound {n : Nat} {p : List Nat} (hp : p ∈ partitions n) {v : Nat} (hv : v<n) :
    readLabel p v < blockCount p :=
  (ComposeFlats.count_le p _).mp (Nat.le_refl _) _ (List.mem_of_getElem? (lookup hp hv))

private theorem rep_spec {n : Nat} {p : List Nat} (hp : p ∈ partitions n) {i : Nat}
    (hi : i < blockCount p) : rep n p i < n ∧ readLabel p (rep n p i)=i := by
  have ex : ∃ v < n, readLabel p v=i := by
    obtain ⟨v,hv,eq⟩ := List.mem_iff_getElem.mp ((valid _ _ hp).2.2 i hi)
    exact ⟨v,by simpa [(valid _ _ hp).1] using hv,by simp [readLabel,hv,eq]⟩
  simpa only [rep,dite_eq_left ex] using Classical.choose_spec ex

private theorem label_path {g : Graph} (S : EdgeSubset g) {u v : Nat}
    (hu : u<g.order) (hv : v<g.order) :
    readLabel (code S) u = readLabel (code S) v ↔ Reach (incidence S) u v := by
  have s := components_spec g (incidence S)
  have key := s.2 u hu v hv
  rwa [lookup s.1 hu,lookup s.1 hv,Option.some.injEq] at key

private theorem bijective_length (xs ys : List Nat) (f : Nat → Nat) (nx : xs.Nodup)
    (ny : ys.Nodup) (into : ∀ x ∈ xs, f x ∈ ys)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x=y)
    (onto : ∀ y ∈ ys, ∃ x ∈ xs, f x=y) : xs.length = ys.length := by
  have nd (ls : List Nat) (sub : ls ⊆ xs) (n : ls.Nodup) : (ls.map f).Nodup := by
    induction ls with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨miss,tail⟩ := List.nodup_cons.mp n
      apply List.nodup_cons.mpr
      constructor
      · intro hit
        obtain ⟨w,hw,eq⟩ := List.mem_map.mp hit
        have e := inj w (sub (by simp [hw])) z (sub (by simp)) eq
        exact miss (e ▸ hw)
      · exact ih (by intro w hw; exact sub (by simp [hw])) tail
  have mapped : (xs.map f).Nodup := nd xs (by intro w hw; exact hw) nx
  have perm : (xs.map f).Perm ys := by
    apply (List.perm_ext_iff_of_nodup mapped ny).mpr
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact into x hx
    · intro hy
      exact List.mem_map.mpr (onto y hy)
  simpa only [List.length_map] using perm.length_eq

abbrev addEdge {g : Graph} (S : EdgeSubset g) (e : GroundEdge g) : EdgeSubset g :=
  fun d => S d ∨ d=e

/-- A new edge between distinct components identifies exactly its two classes. -/
theorem components_merge {g : Graph} (S : EdgeSubset g) (e : GroundEdge g) (fresh : ¬close S e) :
    blockCount (components g (incidence S)) =
      blockCount (components g (incidence (addEdge S e))) + 1 := by
  let p := code S
  let T := addEdge S e
  let q := code T
  let n := g.order
  let L := readLabel p
  let M := readLabel q
  let a := e.val.1
  let b := e.val.2
  let A := L a
  let B := L b
  have ground := ((edge_mem g _ _).mp e.property).2
  have ha : a < n := ground.1
  have hb : b < n := ground.2.1
  have lp : p ∈ partitions n := (components_spec g (incidence S)).1
  have lq : q ∈ partitions n := (components_spec g (incidence T)).1
  have old {u v : Nat} (hu : u<n) (hv : v<n) : L u=L v ↔ Reach (incidence S) u v :=
    label_path S hu hv
  have newEq {u v : Nat} (hu : u<n) (hv : v<n) : M u=M v ↔ Reach (incidence T) u v :=
    label_path T hu hv
  have ab : A ≠ B := fun same => fresh ((old ha hb).mp same)
  have connected : M a = M b := (newEq ha hb).mpr (subset_close T e (Or.inr rfl))
  have lifts {u v : Nat} (hu : u<n) (hv : v<n) (eq : L u=L v) : M u=M v :=
    (newEq hu hv).mpr (close_mono (fun _ h => Or.inl h) ((old hu hv).mp eq))
  let keep := fun z : Nat => if z = B then false else true
  have keep_iff (z : Nat) : keep z = true ↔ z ≠ B := by
    by_cases h : z = B <;> simp [keep, h]
  let xs := (List.range (blockCount p)).filter keep
  let ys := List.range (blockCount q)
  let f := fun i => M (rep n p i)
  have mem (i : Nat) : i∈xs ↔ i<blockCount p ∧ i≠B := by
    simp only [xs, List.mem_filter, List.mem_range, keep_iff]
  have mapping : xs.length=ys.length := by
    apply bijective_length xs ys f (List.nodup_range.filter _) List.nodup_range
    · intro i hi
      exact List.mem_range.mpr (bound lq (rep_spec lp ((mem i).mp hi).1).1)
    · intro i hi j hj ij
      obtain ⟨li,ni⟩ := (mem i).mp hi
      obtain ⟨lj,nj⟩ := (mem j).mp hj
      obtain ⟨vi,oi⟩ := rep_spec lp li
      obtain ⟨vj,oj⟩ := rep_spec lp lj
      rcases reach_insert e ((newEq vi vj).mp ij) with h|⟨l,r⟩|⟨l,r⟩
      · exact oi.symm.trans (((old vi vj).mpr h).trans oj)
      · exact False.elim (nj (oj.symm.trans ((old hb vj).mpr r).symm))
      · exact False.elim (ni (oi.symm.trans ((old vi hb).mpr l)))
    · intro j hj
      have jq : j<blockCount q := List.mem_range.mp hj
      obtain ⟨uv,uvj⟩ := rep_spec lq jq
      let u := rep n q j
      have k : L u<blockCount p := bound lp uv
      by_cases hit : L u=B
      · have Aok : A<blockCount p := bound lp ha
        obtain ⟨va,valA⟩ := rep_spec lp Aok
        refine ⟨A,(mem A).mpr ⟨Aok,ab⟩,?_⟩
        exact (lifts va ha valA).trans (connected.trans ((lifts uv hb hit).symm.trans uvj))
      · obtain ⟨v,eq⟩ := rep_spec lp k
        exact ⟨L u,(mem _).mpr ⟨k,hit⟩,(lifts v uv eq).trans uvj⟩
  have length_except (ls : List Nat) (nd : ls.Nodup) (h : B ∈ ls) :
      (ls.filter keep).length + 1 = ls.length := by
    induction ls with
    | nil => simp at h
    | cons z zs ih =>
      obtain ⟨missing, tailND⟩ := List.nodup_cons.mp nd
      by_cases zz : z = B
      · subst z
        have unchanged : zs.filter keep = zs := by
          apply List.filter_eq_self.mpr
          intro w hw
          exact (keep_iff w).mpr (fun eq => missing (eq ▸ hw))
        have drop : keep B = false := by simp [keep]
        simp [drop, unchanged]
      · have tail : B ∈ zs := (List.mem_cons.mp h).resolve_left (Ne.symm zz)
        have retain : keep z = true := (keep_iff z).mpr zz
        simpa [retain] using congrArg Nat.succ (ih tailND tail)
  have removed : xs.length + 1 = (List.range (blockCount p)).length :=
    length_except (List.range (blockCount p)) List.nodup_range
      (List.mem_range.mpr (bound lp hb))
  change blockCount p = blockCount q + 1
  rw [mapping] at removed
  simpa only [ys, List.length_range] using removed.symm

theorem rank_increment {g : Graph} (S : EdgeSubset g) (e : GroundEdge g) (fresh : ¬close S e) :
    orderedRank (addEdge S e) = orderedRank S+1 := by
  have merge := components_merge S e fresh
  have cap := (valid _ _ (components_spec g (incidence S)).1).2.1
  change g.order - blockCount (components g (incidence (addEdge S e))) =
    g.order - blockCount (components g (incidence S)) + 1
  grind

private theorem rank_of_same_paths {g : Graph} (S T : EdgeSubset g)
    (same : ∀ u v, Reach (incidence S) u v ↔ Reach (incidence T) u v) :
    orderedRank S = orderedRank T := by
  have a := components_spec g (incidence S)
  have codes : code S = code T := by
    apply components_unique
    exact ⟨a.1,fun u hu v hv => (a.2 u hu v hv).trans (same u v)⟩
  exact congrArg (fun p => g.order-blockCount p) codes

theorem rank_unchanged {g : Graph} (S : EdgeSubset g) (e : GroundEdge g) (dep : close S e) :
    orderedRank (addEdge S e) = orderedRank S := by
  apply rank_of_same_paths
  intro u v
  constructor
  · intro path
    rcases reach_insert e path with walk|⟨left,right⟩|⟨left,right⟩
    · exact walk
    · exact reach_trans left (reach_trans dep right)
    · exact reach_trans left (reach_trans (reach_symm dep) right)
  · exact close_mono (fun _ h => Or.inl h)

private abbrev empty (g : Graph) : EdgeSubset g := fun _ => False

theorem rank_empty (g : Graph) : orderedRank (empty g)=0 := by
  let S := empty g
  let p := code S
  have hp : p∈partitions g.order := (components_spec g (incidence S)).1
  have noPath {u v : Nat} (path : Reach (incidence S) u v) : u=v := by
    induction path with
    | refl => rfl
    | step _ orEdge _ => rcases orEdge with ⟨d,absurd,_⟩|⟨d,absurd,_⟩ <;> exact absurd.elim
  have len := bijective_length (List.range g.order) (List.range (blockCount p))
    (readLabel p) List.nodup_range List.nodup_range
    (fun u hu => List.mem_range.mpr (bound hp (List.mem_range.mp hu)))
    (fun u hu v hv eq => noPath ((label_path S (List.mem_range.mp hu) (List.mem_range.mp hv)).mp eq))
    (fun i hi => let r := rep_spec hp (List.mem_range.mp hi)
                 ⟨_,List.mem_range.mpr r.1,r.2⟩)
  simp only [List.length_range] at len
  change g.order - blockCount p = 0
  exact Nat.sub_eq_zero_of_le (Nat.le_of_eq len)

end GraphicKL.GraphicRank

namespace GraphicKL.GraphicRank
open CycleMatroid OrderedFlatBridge GraphicFlats

def selected {g : Graph} (es : List (GroundEdge g)) : EdgeSubset g := fun e => e∈es

/-- An independent sequence adjoins each edge between distinct components
    of the previously chosen edges. This is the closure independence criterion. -/
def Forest {g : Graph} : List (GroundEdge g) → Prop
  | [] => True
  | e::es => Forest es ∧ ¬close (selected es) e

private theorem selected_cons {g : Graph} (e : GroundEdge g) (es : List (GroundEdge g)) :
    selected (e::es) = addEdge (selected es) e := by
  funext f
  exact propext (by simp [selected,addEdge,or_comm])

theorem forest_nodup {g : Graph} {es : List (GroundEdge g)} (h : Forest es) : es.Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    exact List.nodup_cons.mpr ⟨fun mem => h.2 (subset_close _ _ mem),ih h.1⟩

theorem forest_rank {g : Graph} {es : List (GroundEdge g)} (h : Forest es) :
    orderedRank (selected es) = es.length := by
  induction es with
  | nil =>
    have eq : selected ([] : List (GroundEdge g)) = empty g := by
      funext e
      apply propext
      simp [selected,empty]
    rw [eq]
    exact rank_empty g
  | cons e es ih =>
    rw [selected_cons,rank_increment _ _ h.2,ih h.1,List.length_cons]

def Spans {g : Graph} (es : List (GroundEdge g)) (S : EdgeSubset g) :=
  ∀ e, S e → close (selected es) e

theorem spanning_forest_rank {g : Graph} (S : EdgeSubset g) {es : List (GroundEdge g)}
    (forest : Forest es) (included : ∀ e∈es, S e) (span : Spans es S) :
    es.length = orderedRank S := by
  rw [← forest_rank forest]
  apply rank_of_same_paths
  intro u v
  constructor
  · exact close_mono included
  · intro walk
    apply reach_map (F := incidence S) (H := incidence (selected es)) _ walk
    rintro i j ⟨d,sd,dir⟩
    have path := span d sd
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact path
    · exact reach_symm path

/-- Extend a forest in S by considering the edges in a finite list. Retained
    edges preserve independence. Skipped edges of S are already spanned. -/
private theorem extend {g : Graph} (S : EdgeSubset g) (candidates seed : List (GroundEdge g))
    (ind : Forest seed) (inside : ∀ e∈seed, S e) :
    ∃ es : List (GroundEdge g), Forest es ∧ (∀ e∈es, S e) ∧
      seed.length≤es.length ∧ (∀ e∈seed, e∈es) ∧
        ∀ e∈candidates, S e → close (selected es) e := by
  classical
  induction candidates generalizing seed with
  | nil => exact ⟨seed,ind,inside,Nat.le_refl _,fun _ h => h,by simp⟩
  | cons a choices ih =>
    by_cases add : S a ∧ ¬close (selected seed) a
    · obtain ⟨es,forest,supp,len,sub,span⟩ := ih (a::seed) ⟨ind,add.2⟩ (by
        intro e he
        rcases List.mem_cons.mp he with rfl|h
        · exact add.1
        · exact inside e h)
      have longer : seed.length ≤ es.length :=
        Nat.le_trans (Nat.le_succ seed.length) len
      refine ⟨es, forest, supp, longer, fun e he => sub e (by simp [he]), ?_⟩
      intro e h se
      rcases List.mem_cons.mp h with eq | tail
      · subst e
        exact subset_close (selected es) a (sub a (by simp))
      · exact span e tail se
    · obtain ⟨es,forest,supp,len,sub,span⟩ := ih seed ind inside
      refine ⟨es,forest,supp,len,sub,?_⟩
      intro e h se
      rcases List.mem_cons.mp h with eq | tail
      · subst e
        have already : close (selected seed) a := Classical.byContradiction
          (fun no => add ⟨se,no⟩)
        exact close_mono sub already
      · exact span e tail se

theorem forest_extension {g : Graph} (S : EdgeSubset g) {seed : List (GroundEdge g)}
    (forest : Forest seed) (included : ∀ e∈seed, S e) :
    ∃ es : List (GroundEdge g), Forest es ∧ (∀ e∈es, S e) ∧
      seed.length≤es.length ∧ (∀ e∈seed, e∈es) ∧ Spans es S := by
  obtain ⟨es,ind,supp,len,sub,span⟩ := extend S (cycleMatroid g).elements seed forest included
  exact ⟨es,ind,supp,len,sub,fun e he => span e ((cycleMatroid g).complete e) he⟩

/-- The component-count formula equals the maximum size of an independent
    subset of the actual finite matroid ground type. -/
theorem rank_is_maximum {g : Graph} (S : EdgeSubset g) :
    (∃ es : List (GroundEdge g), Forest es ∧ (∀ e∈es, S e) ∧ es.length=orderedRank S) ∧
      (∀ es : List (GroundEdge g), Forest es → (∀ e∈es, S e) → es.length≤orderedRank S) := by
  constructor
  · obtain ⟨es,forest,sub,_,_,span⟩ := forest_extension (seed := []) S
      (by trivial) (by simp)
    exact ⟨es,forest,sub,spanning_forest_rank S forest sub span⟩
  · intro seed forest included
    obtain ⟨es,ind,sub,len,_,span⟩ := forest_extension S forest included
    exact Nat.le_trans len (Nat.le_of_eq (spanning_forest_rank S ind sub span))

theorem maximal_forest_rank {g : Graph} (S : EdgeSubset g) (es : List (GroundEdge g))
    (forest : Forest es) (sub : ∀ e∈es, S e)
    (maximal : ∀ e, S e → e ∉ es → ¬ Forest (e::es)) : es.length=orderedRank S := by
  apply spanning_forest_rank S forest sub
  intro e he
  by_cases inForest : e∈es
  · exact subset_close _ _ inForest
  · exact Classical.byContradiction (fun fresh => maximal e he inForest ⟨forest,fresh⟩)

end GraphicKL.GraphicRank
