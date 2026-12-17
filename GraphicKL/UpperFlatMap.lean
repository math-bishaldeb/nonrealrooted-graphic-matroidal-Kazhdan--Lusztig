import GraphicKL.EdgeFlatPolynomial

namespace GraphicKL.UpperFlatMap
open GraphicFlats FlatConnectivity GraphicContraction EdgeFlatPolynomial

noncomputable section
open Classical

abbrev Included (X U : EdgeSet) : Prop := ∀ x y, X x y → U x y

private theorem incl_trans {X U V : EdgeSet} (xu : Included X U) (uv : Included U V) :
    Included X V := fun x y h => uv x y (xu x y h)

/-- Positive flats strictly above a given flat, in the order inherited
    from the ambient powerset enumeration. -/
def posAbove (g : Graph) (X : EdgeSet) : List EdgeSet :=
  (positiveFlats g).filter fun U =>
    if Included X U ∧ edgeRank g X < edgeRank g U then true else false

theorem mem_posAbove (g : Graph) (X U : EdgeSet) :
    U ∈ posAbove g X ↔ Closed g U ∧ Included X U ∧ edgeRank g X < edgeRank g U := by
  have test (P : Prop) [Decidable P] :
      (if P then true else false) = true ↔ P := by
    by_cases h : P <;> simp [h]
  simp only [posAbove, List.mem_filter, flat_membership, test]
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · rintro ⟨cl, inc, lt⟩
    have pos : 0 < edgeRank g U :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    exact ⟨⟨cl, pos⟩, inc, lt⟩

/-- Image of a flat in the simplified graph obtained by contracting X. -/
def down (g : Graph) (X U : EdgeSet) : EdgeSet :=
  let p := components g X
  edgeImage g p (outsidePart g p U)

/-- Pull back an edge set and adjoin the contracted flat. -/
def up (g : Graph) (X T : EdgeSet) : EdgeSet :=
  let p := components g X
  joined g p (edgePreimage g p T)

private theorem base_eq {g : Graph} {X : EdgeSet} (hX : Closed g X) :
    internal g (components g X) = X := by
  rw [internal_components]
  funext u v
  exact propext (hX u v).symm

theorem up_contains {g : Graph} {X : EdgeSet} (hX : Closed g X) (T : EdgeSet) :
    Included X (up g X T) := by
  intro x y edge
  exact Or.inl (show internal g (components g X) x y by rw [base_eq hX]; exact edge)

theorem down_self {g : Graph} {X : EdgeSet} (_sym : Symmetric g) (hX : Closed g X) :
    down g X X = (fun _ _ => False) := by
  funext i j
  apply propext
  refine ⟨?_,False.elim⟩
  rintro ⟨_,x,y,_,_,_,cross,inside⟩
  have internalEdge : internal g (components g X) x y := by
    rw [base_eq hX]
    exact inside
  exact cross.2 (congrArg (fun a : Option Nat => a.getD 0) internalEdge.2)

theorem down_mono (g : Graph) (X : EdgeSet) {U V : EdgeSet} (h : Included U V) :
    Included (down g X U) (down g X V) := by
  rintro i j ⟨ij,x,y,e,xi,yj,cross,hU⟩
  exact ⟨ij,x,y,e,xi,yj,cross,h x y hU⟩

theorem up_mono (g : Graph) (X : EdgeSet) {S T : EdgeSet} (h : Included S T) :
    Included (up g X S) (up g X T) := by
  rintro x y (inside|⟨e,cross,hS⟩)
  · exact Or.inl inside
  · exact Or.inr ⟨e,cross,h _ _ hS⟩

private theorem from_upper {g : Graph} {X U : EdgeSet} (sym : Symmetric g)
    (hX : Closed g X) (hU : Closed g U) (hXU : Included X U) :
    Closed (minor g X) (down g X U) ∧ up g X (down g X U) = U ∧
    edgeRank g X + edgeRank (minor g X) (down g X U) = edgeRank g U := by
  let p := components g X
  have legal : p ∈ partitions g.order := (components_spec g X).1
  have conn : AllConnected g p := components_connected sym (supported_closed hX)
  have inside : internal g p = X := base_eq hX
  have inc : Included (internal g p) U := by rw [inside]; exact hXU
  obtain ⟨out,restore⟩ := (upper_interval legal).1 U hU inc
  obtain ⟨cl,back⟩ := (flat_correspondence sym legal conn).1 (outsidePart g p U) out
  refine ⟨cl,?_,?_⟩
  · change joined g p (edgePreimage g p (edgeImage g p (outsidePart g p U))) = U
    rw [back,restore]
  · have rank := contraction_rank sym legal conn (outsidePart g p U)
    rw [restore,inside] at rank
    exact rank

theorem down_closed {g : Graph} {X U : EdgeSet} (sym : Symmetric g)
    (hX : Closed g X) (hU : Closed g U) (hXU : Included X U) :
    Closed (minor g X) (down g X U) := (from_upper sym hX hU hXU).1

theorem up_down {g : Graph} {X U : EdgeSet} (sym : Symmetric g)
    (hX : Closed g X) (hU : Closed g U) (hXU : Included X U) :
    up g X (down g X U) = U := (from_upper sym hX hU hXU).2.1

theorem rank_sum {g : Graph} {X U : EdgeSet} (sym : Symmetric g)
    (hX : Closed g X) (hU : Closed g U) (hXU : Included X U) :
    edgeRank g X + edgeRank (minor g X) (down g X U) = edgeRank g U :=
  (from_upper sym hX hU hXU).2.2

theorem down_rank {g : Graph} {X U : EdgeSet} (sym : Symmetric g)
    (hX : Closed g X) (hU : Closed g U) (hXU : Included X U) :
    edgeRank (minor g X) (down g X U) = edgeRank g U - edgeRank g X := by
  have h := rank_sum sym hX hU hXU
  rw [← h, Nat.add_sub_cancel_left]

private theorem from_minor {g : Graph} {X T : EdgeSet} (sym : Symmetric g)
    (hX : Closed g X) (hT : Closed (minor g X) T) :
    Closed g (up g X T) ∧ down g X (up g X T) = T := by
  let p := components g X
  have legal : p ∈ partitions g.order := (components_spec g X).1
  have conn : AllConnected g p := components_connected sym (supported_closed hX)
  obtain ⟨c,back⟩ := (flat_correspondence sym legal conn).2.1 T hT
  obtain ⟨cl,_,restore⟩ := (upper_interval legal).2 (edgePreimage g p T) c
  refine ⟨cl,?_⟩
  change edgeImage g p (outsidePart g p (joined g p (edgePreimage g p T))) = T
  rw [restore,back]

theorem reindex {α β : Type} (xs : List α) (ys : List β)
    (f : α → β) (j : β → α) (nx : xs.Nodup) (ny : ys.Nodup)
    (forth : ∀ a ∈ xs, f a ∈ ys ∧ j (f a) = a)
    (back : ∀ b ∈ ys, j b ∈ xs ∧ f (j b) = b) : (xs.map f).Perm ys := by
  have inj {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (e : f a=f b) : a=b :=
    (forth a ha).2.symm.trans ((congrArg j e).trans (forth b hb).2)
  have nodup (ts : List α) (nt : ts.Nodup) (sub : ts ⊆ xs) : (ts.map f).Nodup := by
    induction ts with
    | nil => simp
    | cons a ts ih =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nt
      have subTail : ts ⊆ xs := by intro t ht; exact sub (by simp [ht])
      apply List.nodup_cons.mpr
      refine ⟨?_,ih tail subTail⟩
      intro bad
      obtain ⟨b,hb,e⟩ := List.mem_map.mp bad
      have eq := inj (subTail hb) (sub (by simp)) e
      exact absent (eq ▸ hb)
  apply perm_of_same _ _ (nodup xs nx (by intro v h; exact h)) ny
  intro y
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact (forth a ha).1
  · intro h
    exact List.mem_map.mpr ⟨j y,(back y h).1,(back y h).2⟩

private theorem positive_nodup {g : Graph} (sym : Symmetric g) : (positiveFlats g).Nodup :=
  (flat_permutation sym).nodup_iff.mpr (properClosures_nodup sym)

/-- Adding the same contracted rank preserves and reflects strict order. -/
private theorem rank_lt_iff {r a b u v : Nat}
    (hu : r + a = u) (hv : r + b = v) : u < v ↔ a < b := by
  rw [← hu, ← hv]
  constructor
  · exact fun h => Nat.lt_of_add_lt_add_left h
  · intro h
    grind

private theorem rank_pos_iff {r a u : Nat} (hu : r + a = u) :
    r < u ↔ 0 < a :=
  rank_lt_iff (Nat.add_zero r) hu

theorem down_perm {g : Graph} {X : EdgeSet} (sym : Symmetric g) (hX : Closed g X) :
    ((posAbove g X).map (down g X)).Perm (positiveFlats (minor g X)) := by
  have symMinor : Symmetric (minor g X) :=
    quotient_symmetric sym (components g X)
  have nx : (posAbove g X).Nodup := (positive_nodup sym).filter _
  have ny : (positiveFlats (minor g X)).Nodup := positive_nodup symMinor
  apply reindex (posAbove g X) (positiveFlats (minor g X))
    (down g X) (up g X) nx ny
  · intro U h
    obtain ⟨cl, contains, lt⟩ := (mem_posAbove g X U).mp h
    obtain ⟨c, inv, eq⟩ := from_upper sym hX cl contains
    have pos : 0 < edgeRank (minor g X) (down g X U) :=
      (rank_pos_iff eq).mp lt
    exact ⟨(flat_membership (minor g X) (down g X U)).mpr ⟨c, pos⟩, inv⟩
  · intro T h
    obtain ⟨cl, pos⟩ := (flat_membership (minor g X) T).mp h
    obtain ⟨c, inv⟩ := from_minor sym hX cl
    have contains := up_contains hX T
    have eq := rank_sum sym hX c contains
    rw [inv] at eq
    have lt : edgeRank g X < edgeRank g (up g X T) :=
      (rank_pos_iff eq).mpr pos
    exact ⟨(mem_posAbove g X (up g X T)).mpr ⟨c, contains, lt⟩, inv⟩

theorem down_perm_above {g : Graph} {X U : EdgeSet} (sym : Symmetric g)
    (hX : Closed g X) (hU : Closed g U) (hXU : Included X U) :
    ((posAbove g U).map (down g X)).Perm (posAbove (minor g X) (down g X U)) := by
  have ru := rank_sum sym hX hU hXU
  have symMinor : Symmetric (minor g X) :=
    quotient_symmetric sym (components g X)
  have nx : (posAbove g U).Nodup := (positive_nodup sym).filter _
  have ny : (posAbove (minor g X) (down g X U)).Nodup :=
    (positive_nodup symMinor).filter _
  apply reindex (posAbove g U) (posAbove (minor g X) (down g X U))
    (down g X) (up g X) nx ny
  · intro V h
    obtain ⟨cl, uv, lt⟩ := (mem_posAbove g U V).mp h
    obtain ⟨c, inv, rv⟩ := from_upper sym hX cl (incl_trans hXU uv)
    have rankLt : edgeRank (minor g X) (down g X U) <
        edgeRank (minor g X) (down g X V) :=
      (rank_lt_iff ru rv).mp lt
    exact ⟨(mem_posAbove (minor g X) (down g X U) (down g X V)).mpr
      ⟨c, down_mono g X uv, rankLt⟩, inv⟩
  · intro T h
    obtain ⟨cl, inc, lt⟩ := (mem_posAbove (minor g X) (down g X U) T).mp h
    obtain ⟨c, inv⟩ := from_minor sym hX cl
    have contains : Included U (up g X T) := by
      have lifted := up_mono g X inc
      rw [up_down sym hX hU hXU] at lifted
      exact lifted
    have rt := rank_sum sym hX c (up_contains hX T)
    rw [inv] at rt
    have rankLt : edgeRank g U < edgeRank g (up g X T) :=
      (rank_lt_iff ru rt).mpr lt
    exact ⟨(mem_posAbove g U (up g X T)).mpr ⟨c, contains, rankLt⟩, inv⟩

end
end GraphicKL.UpperFlatMap
