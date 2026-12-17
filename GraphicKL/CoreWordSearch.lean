import GraphicKL.CoreBlockSearch
import GraphicKL.ComponentCode

namespace GraphicKL.CoreWordSearch
open PartitionSums CoreBlockSearch Encoding ColumnCharges

def cross (p : List Nat) :=
  PageExtensions.weightedCrossings (Encoding.read p) corePairs

def cut (d : Nat) := 32 * (3136 - d)

def best (k : Nat) :=
  if k = 4 then 112 else if k = 6 then 60 else 0

def nextLoss (k : Nat) :=
  if k = 4 then 116 else if k = 6 then 64 else 6

def multiplicity (k : Nat) :=
  if k = 6 then 28 else 1

private theorem read_eq_getElem (p : List Nat) (i : Nat)
    (hi : i < p.length) :
    Encoding.read p i = p[i] := by
  rw [Encoding.read, List.getElem?_eq_getElem hi] <;> rfl

private def advance (bit : Bool) (xs : List Entry) : List Entry :=
  xs.filterMap (fun t => match t.1 with
    | [] => none
    | v :: vs => if v = bit then some (vs, t.2) else none)

private theorem advance_mem {bit : Bool} {vs : List Bool}
    {c : Int} {xs : List Entry}
    (h : (bit :: vs, c) ∈ xs) :
    (vs, c) ∈ advance bit xs := by
  exact List.mem_filterMap.mpr ⟨_, h, by simp⟩

/-- Scan each row with a running minimum and constant stack space. -/
private def minimum (fallback : Int) (xs : List Entry) : Int :=
  xs.foldl (fun bestSoFar x => min bestSoFar x.2) fallback

private theorem minimum_le_start (b : Int) (xs : List Entry) :
    minimum b xs ≤ b := by
  induction xs generalizing b with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    change minimum (min b t.2) ts ≤ b
    exact Int.le_trans (ih (min b t.2)) (Int.min_le_left ..)

private theorem minimum_le (b : Int) {xs : List Entry}
    {x : Entry} (h : x ∈ xs) :
    minimum b xs ≤ x.2 := by
  induction xs generalizing b with
  | nil => simp at h
  | cons t ts ih =>
    change minimum (min b t.2) ts ≤ x.2
    rcases List.mem_cons.mp h with eq | ht
    · subst x
      exact Int.le_trans (minimum_le_start _ _) (Int.min_le_right ..)
    · exact ih (min b t.2) ht

private def imass {α : Type} (f : α → Int) (xs : List α) :=
  (xs.map f).sum

private theorem imono {α : Type} (xs : List α) (a b : α → Int)
    (h : ∀ j ∈ xs, a j ≤ b j) :
    imass a xs ≤ imass b xs := by
  induction xs with
  | nil =>
    simp [imass]
  | cons j js ih =>
    have one := h j (by simp)
    have rest := ih (fun r hr => h r (by simp [hr]))
    change a j + imass a js ≤ b j + imass b js
    exact Int.add_le_add one rest

/-- A branch retains only the compatible suffixes for each label.
The recursive call takes concrete rows, so looking up a label never
replays the moves on its ancestors. -/
private abbrev Rows := List (List Entry)

private def row : Rows → Nat → List Entry
  | [], _ => []
  | xs :: _, 0 => xs
  | _ :: rest, j+1 => row rest j

private def tabulate : Nat → (Nat → List Entry) → Rows
  | 0, _ => []
  | n+1, f => f 0 :: tabulate n (fun i => f (i+1))

private theorem row_tabulate (n : Nat) (f : Nat → List Entry)
    (j : Nat) (hj : j < n) : row (tabulate n f) j = f j := by
  induction n generalizing j f with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      exact ih (f := fun i => f (i+1)) (j := j) (Nat.lt_of_succ_lt_succ hj)

@[noinline] private def initial (k : Nat) (xs : List Entry) : Rows :=
  tabulate k (fun _ => xs)

private theorem initial_row (k : Nat) (xs : List Entry) (j : Nat) (hj : j < k) :
    row (initial k xs) j = xs :=
  row_tabulate k (fun _ => xs) j hj

@[noinline] private def move (k : Nat) (db : Rows) (a : Nat) : Rows :=
  tabulate k (fun j => advance (a == j) (row db j))

private theorem move_row (k : Nat) (db : Rows) (a j : Nat) (hj : j < k) :
    row (move k db a) j = advance (a == j) (row db j) :=
  row_tabulate k (fun t => advance (a == t) (row db t)) j hj

private def test (k : Nat) (db : Rows) :=
  decide (imass (fun j => minimum (budget k + 1) (row db j))
    (List.range k) ≤ budget k)

private def walk (k : Nat) : Nat → Nat → Rows → List (List Nat)
  | 0, _, _ => [[]]
  | n + 1, used, db =>
    (List.range (min k (used + 1))).flatMap fun a =>
      let ds := move k db a
      if test k ds then
        (walk k n (max used (a + 1)) ds).map (a :: ·)
      else []

def nearWords (k : Nat) :=
  walk k 32 0 (initial k (pool k))

private def legal : Nat → List Nat → Prop
  | _, [] => True
  | used, a :: as =>
    a ≤ used ∧ legal (max used (a + 1)) as

private theorem legal_append (u : Nat) (xs ys : List Nat) :
    legal u (xs ++ ys) ↔
      legal u xs ∧
        legal (xs.foldl (fun t x => max t (x + 1)) u) ys := by
  induction xs generalizing u with
  | nil =>
    simp [legal]
  | cons x xs ih =>
    simp only [List.cons_append, List.foldl_cons, legal,
      ih, and_assoc]

private theorem legal_partition {n : Nat} {p : List Nat}
    (hp : p ∈ partitions n) :
    legal 0 p := by
  induction n generalizing p with
  | zero =>
    have e : p = [] := by
      simpa [partitions] using hp
    simp [e, legal]
  | succ n ih =>
    obtain ⟨q, hq, a, ha, rfl⟩ := ComponentCode.children.mp hp
    exact (legal_append 0 q [a]).mpr
      ⟨ih hq, ha, True.intro⟩

private theorem core_legal {p : List Nat}
    (flat : p ∈ FlatSupport.flats witness) :
    legal 0 (coreCode p) := by

  have hp := (List.mem_filter.mp flat).1
  have len := (valid _ _ hp).1
  have ord := order_eq

  have eq : coreCode p = p.take 32 := by
    apply List.ext_getElem
    · change ((List.range 32).map (Encoding.read p)).length = _
      simp <;> omega
    · intro i hi hr

      have i32 : i < 32 := by
        change i < ((List.range 32).map (Encoding.read p)).length at hi
        simpa using hi

      have ip : i < p.length := by
        omega

      change ((List.range 32).map (Encoding.read p))[i] = _

      have hiMap :
          i < ((List.range 32).map (Encoding.read p)).length := hi

      have hiRange : i < (List.range 32).length := by
        simpa only [List.length_range] using i32

      calc
        ((List.range 32).map (Encoding.read p))[i]'hiMap =
            Encoding.read p ((List.range 32)[i]'hiRange) :=
          List.getElem_map (Encoding.read p)
            (l := List.range 32) (i := i) (h := hiMap)
        _ = Encoding.read p i :=
          congrArg (Encoding.read p) (List.getElem_range hiRange)
        _ = (p.take 32)[i]'hr := by
          simpa only [List.getElem_take] using
            (read_eq_getElem p i ip)

  have both : legal 0 (p.take 32 ++ p.drop 32) := by
    simpa using legal_partition hp

  rw [eq]
  exact ((legal_append ..).mp both).1

private theorem walk_complete (k u : Nat) (xs : List Nat)
    (db : Rows) (q : Nat → Int)
    (inDB : ∀ j < k, (xs.map (fun v => v == j), q j) ∈ row db j)
    (within : imass q (List.range k) ≤ budget k)
    (lg : legal u xs)
    (small : ∀ a ∈ xs, a < k) :
    xs ∈ walk k xs.length u db := by

  induction xs generalizing u db with
  | nil =>
    simp [walk]
  | cons a as ih =>
    have tail (j : Nat) (hj : j < k) :
        (as.map (fun v => v == j), q j) ∈ row (move k db a) j := by
      rw [move_row k db a j hj]
      exact advance_mem (inDB j hj)

    have minBound :
        imass
          (fun j => minimum (budget k + 1) (row (move k db a) j))
          (List.range k) ≤ imass q (List.range k) :=
      imono (List.range k)
        (fun j => minimum (budget k + 1) (row (move k db a) j))
        q
        (fun j hj =>
          minimum_le (budget k + 1)
            (tail j (List.mem_range.mp hj)))

    have testBound :
        imass
          (fun j => minimum (budget k + 1) (row (move k db a) j))
          (List.range k) ≤ budget k :=
      Int.le_trans minBound within

    have ok : test k (move k db a) = true := by
      simpa only [test, decide_eq_true_eq] using testBound

    have ar : a < k := small a (by simp)

    simp only [List.length_cons, walk]

    apply List.mem_flatMap.mpr

    refine ⟨a, List.mem_range.mpr ?_, ?_⟩
    · have := lg.1
      omega
    · simp only [ite_eq_left ok]
      exact List.mem_map.mpr
        ⟨_, ih _ _ tail lg.2
          (fun b hb => small b (by simp [hb])), rfl⟩

private theorem sum_terms (xs : List Nat) (o a : Int)
    (n l : Nat → Nat) :
    imass (fun b => o - a * (n b : Int) + (l b : Int)) xs =
      o * (xs.length : Int) -
        a * (mass n xs : Int) +
        (mass l xs : Int) := by

  induction xs with
  | nil =>
    simp [imass, mass]
  | cons b bs ih =>
    change _ + imass _ bs =
      o * ((bs.length + 1 : Nat) : Int) -
        a * ((n b + mass n bs : Nat) : Int) +
        ((l b + mass l bs : Nat) : Int)

    rw [ih]
    simp only [Int.natCast_add, Int.natCast_one,
      Int.mul_add, Int.mul_one]
    omega

private theorem countCells (k : Nat) (f : Nat → Nat)
    (hf : ∀ v < 32, f v < k) :
    mass (fun b => (vertices.filter (hasLabel f b)).length)
      (List.range k) = 32 := by

  have count (b : Nat) (vs : List Nat) :
      (vs.filter (hasLabel f b)).length =
        mass (fun v => if f v = b then 1 else 0) vs := by
    induction vs with
    | nil =>
      rfl
    | cons v vs ih =>
      by_cases eq : f v = b <;>
        simp [hasLabel, eq, mass] at ih ⊢ <;> omega

  simp only [count,
    swapMass (fun b v => if f v = b then 1 else 0)
      (List.range k) vertices]

  calc
    _ = mass (fun _ => 1) vertices := by
      apply mass_congr
      intro v hv
      rw [oneHot List.nodup_range,
        ite_eq_left
          (List.mem_range.mpr (hf v (List.mem_range.mp hv)))]
    _ = 32 := rfl

private theorem charge_total (k : Nat) (f : Nat → Nat)
    (hf : ∀ v < 32, f v < k) :
    imass (fun b => score k (hasLabel f b)) (List.range k) =
      offset k * (k : Int) -
        price k * 32 +
        (mass (fun b => mass (internal (hasLabel f b)) corePairs)
          (List.range k) : Int) := by

  simp only [score_eq, imass]

  have h := sum_terms
    (List.range k) (offset k) (price k)
    (fun b => (vertices.filter (hasLabel f b)).length)
    (fun b => mass (internal (hasLabel f b)) corePairs)

  have cast32 : ((32 : Nat) : Int) = (32 : Int) := rfl

  simpa only [imass, List.length_range, countCells k f hf,
    cast32] using h

private theorem one_le_total (xs : List Nat) (q : Nat → Int)
    (pos : ∀ j, 0 ≤ q j) :
    (0 ≤ imass q xs) ∧
      ∀ j ∈ xs, q j ≤ imass q xs := by

  induction xs with
  | nil =>
    simp [imass]
  | cons x xs ih =>
    change 0 ≤ q x + imass q xs ∧ _

    refine ⟨Int.add_nonneg (pos _) ih.1, ?_⟩

    intro j hj
    change q j ≤ q x + imass q xs

    rcases List.mem_cons.mp hj with rfl | old
    · omega
    · have := ih.2 j old
      have := pos x
      omega

/-- Every core word above the crossing cutoff is visited by the search.
Completeness follows from the aggregate charge bound and from the fact
that the actual block of every color survives each prefix test. -/
theorem complete {p : List Nat}
    (flat : p ∈ FlatSupport.flats witness)
    (k : Nat)
    (idx : k = 4 ∨ k = 6 ∨ k = 8)
    (bk : blockCount p ≤ k)
    (near : cut (nextLoss k) < cross (coreCode p)) :
    coreCode p ∈ nearWords k := by

  let f := Encoding.read (coreCode p)

  have hf (v : Nat) (hv : v < 32) : f v < k := by
    dsimp only [f]
    rw [core_read _ hv]

    have vertexBound : v < witness.order := by
      rw [order_eq]
      omega

    exact Nat.lt_of_lt_of_le
      ((own flat v vertexBound).1) bk

  let q := fun b => score k (hasLabel f b)

  have total := charge_total k f hf

  have loss := losses f (List.range k) List.nodup_range
  have sum := CoreCuts.complementary f corePairs

  rw [construction_numbers.2] at sum

  change cut (nextLoss k) <
    PageExtensions.weightedCrossings f corePairs at near

  have bound : imass q (List.range k) ≤ budget k := by
    dsimp only [q]
    rw [total]

    rcases idx with rfl | rfl | rfl <;>
      simp [cut, nextLoss, price, offset, budget] at near ⊢ <;>
      omega

  have nonneg (j : Nat) : 0 ≤ q j :=
    nonnegative k idx (hasLabel f j)

  have eq : vertices.map f = coreCode p := by
    apply List.ext_getElem
    · change ((List.range 32).map _).length =
        ((List.range 32).map _).length
      simp
    · intro i hi hr

      have entry :=
        read_eq_getElem (coreCode p) i hr

      simpa [vertices, f] using entry

  have start (j : Nat) (hj : j < k) :
      ((coreCode p).map (fun v => v == j), q j) ∈ pool k := by

    have le : q j ≤ imass q (List.range k) :=
      (one_le_total (List.range k) q nonneg).2 j
        (List.mem_range.mpr hj)

    have chargeBound : q j ≤ budget k :=
      Int.le_trans le bound

    have h := in_pool (k := k) (hasLabel f j) chargeBound

    change
      (vertices.map (fun v => f v == j), q j) ∈ pool k at h

    rw [← eq]

    simpa only [List.map_map, Function.comp_def] using h

  have len : (coreCode p).length = 32 := by
    change ((List.range 32).map _).length = 32
    simp

  have small (a : Nat) (ha : a ∈ coreCode p) : a < k := by
    rw [← eq] at ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact hf v (List.mem_range.mp hv)

  have initialDB (j : Nat) (hj : j < k) :
      ((coreCode p).map (fun v => v == j), q j) ∈ row (initial k (pool k)) j := by
    rw [initial_row k (pool k) j hj]
    exact start j hj
  have result := walk_complete k 0 (coreCode p) (initial k (pool k)) q
    initialDB bound (core_legal flat) small
  rw [len] at result
  exact result

/-- Run a single search and share its result between the size and crossing
checks. Keeping this function out of line avoids duplicating the search. -/
@[noinline] private def checkWords (k : Nat) (ws : List (List Nat)) : Bool :=
  decide (ws.length ≤ multiplicity k) &&
    ws.all (fun xs => decide (cross xs ≤ cut (best k)))

@[noinline] def checked (k : Nat) : Bool :=
  checkWords k (nearWords k)

/-- One compiled traversal of the three indices. No prefix rosters or
independently scheduled branch proofs are needed. This theorem uses
Lean's native evaluation trust mechanism. -/
private theorem verified : [4, 6, 8].all checked = true := by
  native_decide

private theorem checked_of_index (k : Nat) (h : k = 4 ∨ k = 6 ∨ k = 8) :
    checked k = true := by
  have mem : k ∈ [4, 6, 8] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact h
  exact List.all_eq_true.mp verified k mem

theorem certificate (k : Nat) (h : k = 4 ∨ k = 6 ∨ k = 8) :
    (nearWords k).length ≤ multiplicity k ∧
      ∀ xs ∈ nearWords k, cross xs ≤ cut (best k) := by

  have yes : checked k = true := checked_of_index k h

  have data :
      decide ((nearWords k).length ≤ multiplicity k) = true ∧
        (nearWords k).all
          (fun xs => decide (cross xs ≤ cut (best k))) = true := by
    simpa only [checked, checkWords, Bool.and_eq_true] using yes

  refine ⟨of_decide_eq_true data.1, ?_⟩

  intro xs hx
  exact of_decide_eq_true
    (List.all_eq_true.mp data.2 xs hx)

end GraphicKL.CoreWordSearch
