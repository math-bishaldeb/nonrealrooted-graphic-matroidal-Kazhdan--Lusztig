import Std

namespace GraphicKL

/-- Vertices are numbered from 0 through order - 1. The adjacency tests below
    are used only on vertices in that range. -/
structure Graph where
  order : Nat
  adj : Nat → Nat → Bool

abbrev Edge := Nat × Nat

def corePairs : List Edge :=
  (List.range 32).flatMap fun u =>
    ((List.range 32).filter fun v => decide (u < v)).map fun v => (u,v)

def pageCount (e : Edge) : Nat :=
  if e.1 % 8 = e.2 % 8 then 0
  else if e.1 / 8 = e.2 / 8 then 32 else 288

def pageTotal (es : List Edge) : Nat := (es.map pageCount).sum

/-- Decode a page number in the lexicographically ordered list of core pairs. -/
def pageEnds : List Edge → Nat → Option Edge
  | [], _ => none
  | e :: es, i =>
      if i < pageCount e then some e else pageEnds es (i - pageCount e)

def isSpoke (u v : Nat) : Bool :=
  match pageEnds corePairs (v - 32) with
  | none => false
  | some (a,b) => u == a || u == b

def witness : Graph where
  order := 32 + pageTotal corePairs
  adj u v :=
    if u < 32 then
      if v < 32 then u != v else isSpoke u v
    else if v < 32 then isSpoke v u else false

/-- Enumerate every page edge at construction time, starting with the first
    unused vertex identifier. Each page contributes the two indicated spokes. -/
def spokes : List Edge → Nat → List Edge
  | [], _ => []
  | e :: es, start =>
      ((List.range (pageCount e)).flatMap fun i =>
        [(e.1, start+i), (e.2, start+i)]) ++ spokes es (start + pageCount e)

def edgeList : List Edge := corePairs ++ spokes corePairs 32

private theorem twoPerPage (xs : List Nat) (e : Edge) (s : Nat) :
    (xs.flatMap fun i => [(e.1,s+i),(e.2,s+i)]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

theorem spokes_length (es : List Edge) (start : Nat) :
    (spokes es start).length = 2 * pageTotal es := by
  induction es generalizing start with
  | nil => rfl
  | cons e es ih =>
    simp only [spokes, List.length_append, twoPerPage, List.length_range, ih,
      pageTotal, List.map_cons, List.sum_cons]
    omega

set_option maxRecDepth 10000 in
theorem construction_numbers :
    corePairs.length = 496 ∧ pageTotal corePairs = 100352 := by decide

theorem order_eq : witness.order = 100384 := by
  change 32 + pageTotal corePairs = _
  rw [construction_numbers.2]

theorem edge_count_eq : edgeList.length = 201200 := by
  rw [edgeList, List.length_append, spokes_length, construction_numbers.1,
    construction_numbers.2]

/-- An increasing enumeration of a clique of the indicated size. -/
def HasClique (n : Nat) (adj : Nat → Nat → Bool) (size : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i < size, f i < n) ∧
    ∀ i j, i < j → j < size → f i < f j ∧ adj (f i) (f j) = true

/-- Chordal-completion characterization of finite graph treewidth. The key
    gives an injective ordering in which later neighbors form a clique (PEO).
    The completion has no clique of size w+2. -/
def HasWidthAtMost (g : Graph) (w : Nat) : Prop :=
  ∃ (adj : Nat → Nat → Bool) (key : Nat → Nat),
    (∀ x < g.order, adj x x = false) ∧
    (∀ x < g.order, ∀ y < g.order, adj x y = adj y x) ∧
    (∀ x < g.order, ∀ y < g.order, g.adj x y = true → adj x y = true) ∧
    (∀ x < g.order, ∀ y < g.order, key x = key y → x = y) ∧
    (∀ x < g.order, ∀ y < g.order, ∀ z < g.order, y ≠ z →
      key x < key y → key x < key z → adj x y = true → adj x z = true →
      adj y z = true) ∧ ¬ HasClique g.order adj (w+2)

def HasWidth31 (g : Graph) : Prop := HasWidthAtMost g 31 ∧ ¬ HasWidthAtMost g 30

end GraphicKL
