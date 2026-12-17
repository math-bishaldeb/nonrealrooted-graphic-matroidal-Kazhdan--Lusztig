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

/- Kernel verification of the finite search.

Four and eight labels are small enough to check directly. For six labels
the same search is checked in two stages. The first proves equality of
the entire block pool with an expanded binary tree. The second uses
fast_eq to run the original walk on this tree and splits the search by
the first three labels. The tree and the five lists of suffixes are
certificate data only. Every entry, including its order, is checked by
the kernel against the definitions above. No external input is needed.
-/

section
-- Keep the memory used by separate reductions from overlapping.
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16384

/- A checkpoint stores the remaining vertices, their incremental prices
and the current charge. Each small subtree is checked independently. -/
private structure State where
  vs : List Nat
  h : Nat → Int
  z : Int

private def root : State := ⟨vertices, fun _ => -price 6, offset 6⟩

private def child (s : State) (b : Bool) : State :=
  let v := s.vs.headD 0
  if b then ⟨s.vs.tail, fun w => s.h w + (cost v w : Int), s.z + s.h v⟩
  else ⟨s.vs.tail, s.h, s.z⟩

private def blocks (s : State) := search (budget 6) s.h s.z s.vs

private def merge (l r : List Entry) :=
  l.map (fun t => (false :: t.1, t.2)) ++
  r.map (fun t => (true :: t.1, t.2))

private def active (s : State) : Bool :=
  !s.vs.isEmpty &&
  decide (s.z + (s.vs.map (fun v => min 0 (s.h v))).sum ≤ budget 6)

private theorem splitBlocks (s : State) (ok : active s = true)
    {l r : List Entry} (hl : blocks (child s false) = l)
    (hr : blocks (child s true) = r) : blocks s = merge l r := by
  rw [← hl, ← hr]
  rcases s with ⟨_|⟨v, vs⟩, h, z⟩
  · simp [active] at ok
  · have le : z + ((v :: vs).map (fun w => min 0 (h w))).sum ≤ budget 6 :=
      by simpa [active] using ok
    unfold blocks
    rw [search]
    split
    · rename_i bad; exact False.elim ((Int.not_lt_of_ge le) bad)
    · rfl

/- Equal suffixes of block membership words share a subtree.
   Expanding the root must reproduce the exact ordered pool, charges included. -/
private inductive Tree where
  | nil
  | leaf (q : Int)
  | fork (l r : Tree)

private def expand : Tree → List Entry
  | .nil => []
  | .leaf q => [([], q)]
  | .fork l r => merge (expand l) (expand r)

private def lo : Tree → Tree
  | .fork l _ => l
  | _ => .nil

private def hi : Tree → Tree
  | .fork _ r => r
  | _ => .nil

private def low : Tree → Int
  | .nil => 16
  | .leaf q => min 16 q
  | .fork l r => min (low l) (low r)

private def allowed (a b c d e f : Tree) : Bool :=
  decide (low a + (low b + (low c + (low d + (low e + (low f + 0))))) ≤ 15)

private abbrev Runner := Nat → Tree → Tree → Tree → Tree → Tree → Tree → List (List Nat)

private def step (recFn : Runner) (u : Nat) (a b c d e f : Tree) :=
    (List.range (min 6 (u + 1))).flatMap fun i =>
      let branch := fun x y z r s t =>
        if allowed x y z r s t then
          (recFn (max u (i+1)) x y z r s t).map (i :: ·)
        else []
      match i with
      | 0 => branch (hi a) (lo b) (lo c) (lo d) (lo e) (lo f)
      | 1 => branch (lo a) (hi b) (lo c) (lo d) (lo e) (lo f)
      | 2 => branch (lo a) (lo b) (hi c) (lo d) (lo e) (lo f)
      | 3 => branch (lo a) (lo b) (lo c) (hi d) (lo e) (lo f)
      | 4 => branch (lo a) (lo b) (lo c) (lo d) (hi e) (lo f)
      | _ => branch (lo a) (lo b) (lo c) (lo d) (lo e) (hi f)
private def fast : Nat → Runner
  | 0 => fun _ _ _ _ _ _ _ => [[]]
  | n+1 => step (fast n)

private theorem advance_merge (bit : Bool) (l r : List Entry) :
    advance bit (merge l r) = if bit then r else l := by
  have eq (b : Bool) (xs : List Entry) :
      advance bit (xs.map (fun t => (b :: t.1, t.2))) =
      if b = bit then xs else [] := by
    induction xs with
    | nil => simp [advance]
    | cons x xs ih =>
      unfold advance at *
      rw [List.map_cons, List.filterMap_cons, ih]
      by_cases h : b = bit <;> simp [h]
  unfold merge advance
  rw [List.filterMap_append]
  change advance bit _ ++ advance bit _ = _
  rw [eq, eq]
  cases bit <;> simp

private theorem goLo (t : Tree) : advance false (expand t) = expand (lo t) := by
  cases t with
  | fork l r => exact advance_merge false _ _
  | _ => rfl

private theorem goHi (t : Tree) : advance true (expand t) = expand (hi t) := by
  cases t with
  | fork l r => exact advance_merge true _ _
  | _ => rfl

private theorem min_expand (t : Tree) (z : Int) :
    minimum (min z 16) (expand t) = min z (low t) := by
  have aux (b : Bool) (q : Int) (xs : List Entry) :
      minimum q (xs.map (fun x => (b :: x.1, x.2))) = minimum q xs := by
    induction xs generalizing q with
    | nil => rfl
    | cons x xs ih => exact ih (min q x.2)
  induction t generalizing z with
  | nil => rfl
  | leaf v =>
    change min (min z 16) v = min z (min 16 v)
    exact Int.min_assoc ..
  | fork l r il ir =>
    simp only [expand, merge, minimum, List.foldl_append]
    change minimum (minimum _ _) _ = _
    rw [aux, aux, il]
    have h := minimum_le_start (min z 16) (expand l)
    rw [il] at h
    have e : min (min z (low l)) 16 = min z (low l) :=
      Int.min_eq_left (Int.le_trans h (Int.min_le_right ..))
    have hr := ir (min z (low l))
    rw [e] at hr
    rw [hr, Int.min_assoc]
    rfl

private theorem minTree (t : Tree) : minimum 16 (expand t) = low t := by
  have h : low t ≤ 16 := by
    induction t with
    | nil => exact Int.le_refl _
    | leaf => exact Int.min_le_left ..
    | fork _ _ ih _ => exact Int.le_trans (Int.min_le_left ..) ih
  simpa only [Int.min_eq_left (Int.le_refl (16 : Int)), Int.min_eq_right h] using min_expand t 16

private theorem test_eq (a b c d e f : Tree) :
    test 6 [expand a, expand b, expand c, expand d, expand e, expand f] = allowed a b c d e f := by
  change decide (minimum 16 (expand a) + (minimum 16 (expand b) +
    (minimum 16 (expand c) + (minimum 16 (expand d) +
    (minimum 16 (expand e) + (minimum 16 (expand f) + 0))))) ≤ (15 : Int)) = _
  simp only [minTree, allowed]

private theorem fast_eq (n u : Nat) (a b c d e f : Tree) :
    walk 6 n u [expand a, expand b, expand c, expand d, expand e, expand f] =
    fast n u a b c d e f := by
  induction n generalizing u a b c d e f with
  | zero => rfl
  | succ n ih =>
    rw [walk, fast, step]
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi'
    have lt := Nat.lt_of_lt_of_le (List.mem_range.mp hi') (Nat.min_le_left ..)
    have cases6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases cases6 with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq : move 6 [expand a, expand b, expand c, expand d, expand e, expand f] 0 =
          [expand (hi a), expand (lo b), expand (lo c), expand (lo d), expand (lo e), expand (lo f)] := by
        simp only [← goLo, ← goHi]
        rfl
      simp only [eq, test_eq, ih]
    · have eq : move 6 [expand a, expand b, expand c, expand d, expand e, expand f] 1 =
          [expand (lo a), expand (hi b), expand (lo c), expand (lo d), expand (lo e), expand (lo f)] := by
        simp only [← goLo, ← goHi]
        rfl
      simp only [eq, test_eq, ih]
    · have eq : move 6 [expand a, expand b, expand c, expand d, expand e, expand f] 2 =
          [expand (lo a), expand (lo b), expand (hi c), expand (lo d), expand (lo e), expand (lo f)] := by
        simp only [← goLo, ← goHi]
        rfl
      simp only [eq, test_eq, ih]
    · have eq : move 6 [expand a, expand b, expand c, expand d, expand e, expand f] 3 =
          [expand (lo a), expand (lo b), expand (lo c), expand (hi d), expand (lo e), expand (lo f)] := by
        simp only [← goLo, ← goHi]
        rfl
      simp only [eq, test_eq, ih]
    · have eq : move 6 [expand a, expand b, expand c, expand d, expand e, expand f] 4 =
          [expand (lo a), expand (lo b), expand (lo c), expand (lo d), expand (hi e), expand (lo f)] := by
        simp only [← goLo, ← goHi]
        rfl
      simp only [eq, test_eq, ih]
    · have eq : move 6 [expand a, expand b, expand c, expand d, expand e, expand f] 5 =
          [expand (lo a), expand (lo b), expand (lo c), expand (lo d), expand (lo e), expand (hi f)] := by
        simp only [← goLo, ← goHi]
        rfl
      simp only [eq, test_eq, ih]

/- Shared suffixes of the six-label pool, in child-before-parent order.
   The left child excludes a vertex and the right child includes it. -/
private def t0 := Tree.leaf 13
private def t1 := Tree.fork Tree.nil t0
private def t2 := Tree.fork Tree.nil t1
private def t3 := Tree.leaf 9
private def t4 := Tree.fork t0 t3
private def t5 := Tree.fork t1 t4
private def t6 := Tree.fork t2 t5
private def t7 := Tree.leaf 6
private def t8 := Tree.fork t3 t7
private def t9 := Tree.fork t4 t8
private def t10 := Tree.fork t5 t9
private def t11 := Tree.fork t6 t10
private def t12 := Tree.leaf 4
private def t13 := Tree.fork t7 t12
private def t14 := Tree.fork t8 t13
private def t15 := Tree.fork t9 t14
private def t16 := Tree.fork t10 t15
private def t17 := Tree.fork t11 t16
private def t18 := Tree.leaf 3
private def t19 := Tree.fork t12 t18
private def t20 := Tree.fork t13 t19
private def t21 := Tree.fork t14 t20
private def t22 := Tree.fork t15 t21
private def t23 := Tree.fork t16 t22
private def t24 := Tree.fork t17 t23
private def t25 := Tree.fork t18 t18
private def t26 := Tree.fork t19 t25
private def t27 := Tree.fork t20 t26
private def t28 := Tree.fork t21 t27
private def t29 := Tree.fork t22 t28
private def t30 := Tree.fork t23 t29
private def t31 := Tree.fork t24 t30
private def t32 := Tree.fork t18 t12
private def t33 := Tree.fork t25 t32
private def t34 := Tree.fork t26 t33
private def t35 := Tree.fork t27 t34
private def t36 := Tree.fork t28 t35
private def t37 := Tree.fork t29 t36
private def t38 := Tree.fork t30 t37
private def t39 := Tree.fork t31 t38
private def t40 := Tree.leaf 12
private def t41 := Tree.fork Tree.nil t40
private def t42 := Tree.fork t41 Tree.nil
private def t43 := Tree.fork t42 Tree.nil
private def t44 := Tree.fork t43 Tree.nil
private def t45 := Tree.fork t44 Tree.nil
private def t46 := Tree.fork t45 Tree.nil
private def t47 := Tree.fork t46 Tree.nil
private def t48 := Tree.fork t47 Tree.nil
private def t49 := Tree.fork t39 t48
private def t50 := Tree.fork t40 Tree.nil
private def t51 := Tree.fork Tree.nil t50
private def t52 := Tree.fork t51 Tree.nil
private def t53 := Tree.fork t52 Tree.nil
private def t54 := Tree.fork t53 Tree.nil
private def t55 := Tree.fork t54 Tree.nil
private def t56 := Tree.fork t55 Tree.nil
private def t57 := Tree.fork t56 Tree.nil
private def t58 := Tree.fork t0 Tree.nil
private def t59 := Tree.fork t58 Tree.nil
private def t60 := Tree.fork t59 Tree.nil
private def t61 := Tree.fork t60 Tree.nil
private def t62 := Tree.fork t61 Tree.nil
private def t63 := Tree.fork t62 Tree.nil
private def t64 := Tree.fork t63 Tree.nil
private def t65 := Tree.fork t64 Tree.nil
private def t66 := Tree.fork t57 t65
private def t67 := Tree.fork t49 t66
private def t68 := Tree.fork t50 Tree.nil
private def t69 := Tree.fork Tree.nil t68
private def t70 := Tree.fork t69 Tree.nil
private def t71 := Tree.fork t70 Tree.nil
private def t72 := Tree.fork t71 Tree.nil
private def t73 := Tree.fork t72 Tree.nil
private def t74 := Tree.fork t73 Tree.nil
private def t75 := Tree.fork t74 t65
private def t76 := Tree.fork t3 Tree.nil
private def t77 := Tree.fork t76 Tree.nil
private def t78 := Tree.fork t77 Tree.nil
private def t79 := Tree.fork t78 Tree.nil
private def t80 := Tree.fork t79 Tree.nil
private def t81 := Tree.fork t80 Tree.nil
private def t82 := Tree.fork t81 Tree.nil
private def t83 := Tree.fork t82 Tree.nil
private def t84 := Tree.fork t65 t83
private def t85 := Tree.fork t75 t84
private def t86 := Tree.fork t67 t85
private def t87 := Tree.fork t68 Tree.nil
private def t88 := Tree.fork Tree.nil t87
private def t89 := Tree.fork t88 Tree.nil
private def t90 := Tree.fork t89 Tree.nil
private def t91 := Tree.fork t90 Tree.nil
private def t92 := Tree.fork t91 Tree.nil
private def t93 := Tree.fork t92 t65
private def t94 := Tree.fork t93 t84
private def t95 := Tree.fork t7 Tree.nil
private def t96 := Tree.fork t95 Tree.nil
private def t97 := Tree.fork t96 Tree.nil
private def t98 := Tree.fork t97 Tree.nil
private def t99 := Tree.fork t98 Tree.nil
private def t100 := Tree.fork t99 Tree.nil
private def t101 := Tree.fork t100 Tree.nil
private def t102 := Tree.fork t101 Tree.nil
private def t103 := Tree.fork t83 t102
private def t104 := Tree.fork t84 t103
private def t105 := Tree.fork t94 t104
private def t106 := Tree.fork t86 t105
private def t107 := Tree.fork t87 Tree.nil
private def t108 := Tree.fork Tree.nil t107
private def t109 := Tree.fork t108 Tree.nil
private def t110 := Tree.fork t109 Tree.nil
private def t111 := Tree.fork t110 Tree.nil
private def t112 := Tree.fork t111 t65
private def t113 := Tree.fork t112 t84
private def t114 := Tree.fork t113 t104
private def t115 := Tree.fork t12 Tree.nil
private def t116 := Tree.fork t115 Tree.nil
private def t117 := Tree.fork t116 Tree.nil
private def t118 := Tree.fork t117 Tree.nil
private def t119 := Tree.fork t118 Tree.nil
private def t120 := Tree.fork t119 Tree.nil
private def t121 := Tree.fork t120 Tree.nil
private def t122 := Tree.fork t121 Tree.nil
private def t123 := Tree.fork t102 t122
private def t124 := Tree.fork t103 t123
private def t125 := Tree.fork t104 t124
private def t126 := Tree.fork t114 t125
private def t127 := Tree.fork t106 t126
private def t128 := Tree.fork t107 Tree.nil
private def t129 := Tree.fork Tree.nil t128
private def t130 := Tree.fork t129 Tree.nil
private def t131 := Tree.fork t130 Tree.nil
private def t132 := Tree.fork t131 t65
private def t133 := Tree.fork t132 t84
private def t134 := Tree.fork t133 t104
private def t135 := Tree.fork t134 t125
private def t136 := Tree.fork t18 Tree.nil
private def t137 := Tree.fork t136 Tree.nil
private def t138 := Tree.fork t137 Tree.nil
private def t139 := Tree.fork t138 Tree.nil
private def t140 := Tree.fork t139 Tree.nil
private def t141 := Tree.fork t140 Tree.nil
private def t142 := Tree.fork t141 Tree.nil
private def t143 := Tree.fork t142 Tree.nil
private def t144 := Tree.fork t122 t143
private def t145 := Tree.fork t123 t144
private def t146 := Tree.fork t124 t145
private def t147 := Tree.fork t125 t146
private def t148 := Tree.fork t135 t147
private def t149 := Tree.fork t127 t148
private def t150 := Tree.fork t128 Tree.nil
private def t151 := Tree.fork Tree.nil t150
private def t152 := Tree.fork t151 Tree.nil
private def t153 := Tree.fork t152 t65
private def t154 := Tree.fork t153 t84
private def t155 := Tree.fork t154 t104
private def t156 := Tree.fork t155 t125
private def t157 := Tree.fork t156 t147
private def t158 := Tree.fork t143 t143
private def t159 := Tree.fork t144 t158
private def t160 := Tree.fork t145 t159
private def t161 := Tree.fork t146 t160
private def t162 := Tree.fork t147 t161
private def t163 := Tree.fork t157 t162
private def t164 := Tree.fork t149 t163
private def t165 := Tree.fork t150 Tree.nil
private def t166 := Tree.fork Tree.nil t165
private def t167 := Tree.fork t166 t65
private def t168 := Tree.fork t167 t84
private def t169 := Tree.fork t168 t104
private def t170 := Tree.fork t169 t125
private def t171 := Tree.fork t170 t147
private def t172 := Tree.fork t171 t162
private def t173 := Tree.fork t143 t122
private def t174 := Tree.fork t158 t173
private def t175 := Tree.fork t159 t174
private def t176 := Tree.fork t160 t175
private def t177 := Tree.fork t161 t176
private def t178 := Tree.fork t162 t177
private def t179 := Tree.fork t172 t178
private def t180 := Tree.fork t164 t179
private def t181 := Tree.fork t40 t7
private def t182 := Tree.fork t181 Tree.nil
private def t183 := Tree.fork t182 Tree.nil
private def t184 := Tree.fork t183 Tree.nil
private def t185 := Tree.fork t184 Tree.nil
private def t186 := Tree.fork t185 Tree.nil
private def t187 := Tree.fork t186 Tree.nil
private def t188 := Tree.fork t187 Tree.nil
private def t189 := Tree.fork t48 t188
private def t190 := Tree.fork t189 Tree.nil
private def t191 := Tree.fork t190 Tree.nil
private def t192 := Tree.fork t191 Tree.nil
private def t193 := Tree.fork t192 Tree.nil
private def t194 := Tree.fork t193 Tree.nil
private def t195 := Tree.fork t194 Tree.nil
private def t196 := Tree.fork t195 Tree.nil
private def t197 := Tree.fork t180 t196
private def t198 := Tree.fork t57 Tree.nil
private def t199 := Tree.fork t50 t95
private def t200 := Tree.fork t199 Tree.nil
private def t201 := Tree.fork t200 Tree.nil
private def t202 := Tree.fork t201 Tree.nil
private def t203 := Tree.fork t202 Tree.nil
private def t204 := Tree.fork t203 Tree.nil
private def t205 := Tree.fork t204 Tree.nil
private def t206 := Tree.fork t205 Tree.nil
private def t207 := Tree.fork t198 t206
private def t208 := Tree.fork t207 Tree.nil
private def t209 := Tree.fork t208 Tree.nil
private def t210 := Tree.fork t209 Tree.nil
private def t211 := Tree.fork t210 Tree.nil
private def t212 := Tree.fork t211 Tree.nil
private def t213 := Tree.fork t212 Tree.nil
private def t214 := Tree.fork t65 Tree.nil
private def t215 := Tree.fork t214 Tree.nil
private def t216 := Tree.fork t215 Tree.nil
private def t217 := Tree.fork t216 Tree.nil
private def t218 := Tree.fork t217 Tree.nil
private def t219 := Tree.fork t218 Tree.nil
private def t220 := Tree.fork t219 Tree.nil
private def t221 := Tree.fork t220 Tree.nil
private def t222 := Tree.fork t213 t221
private def t223 := Tree.fork t197 t222
private def t224 := Tree.fork t74 Tree.nil
private def t225 := Tree.fork t224 Tree.nil
private def t226 := Tree.fork t68 t96
private def t227 := Tree.fork t226 Tree.nil
private def t228 := Tree.fork t227 Tree.nil
private def t229 := Tree.fork t228 Tree.nil
private def t230 := Tree.fork t229 Tree.nil
private def t231 := Tree.fork t230 Tree.nil
private def t232 := Tree.fork t231 Tree.nil
private def t233 := Tree.fork t232 Tree.nil
private def t234 := Tree.fork t225 t233
private def t235 := Tree.fork t234 Tree.nil
private def t236 := Tree.fork t235 Tree.nil
private def t237 := Tree.fork t236 Tree.nil
private def t238 := Tree.fork t237 Tree.nil
private def t239 := Tree.fork t238 Tree.nil
private def t240 := Tree.fork t239 t221
private def t241 := Tree.fork t83 Tree.nil
private def t242 := Tree.fork t241 Tree.nil
private def t243 := Tree.fork t242 Tree.nil
private def t244 := Tree.fork t243 Tree.nil
private def t245 := Tree.fork t244 Tree.nil
private def t246 := Tree.fork t245 Tree.nil
private def t247 := Tree.fork t246 Tree.nil
private def t248 := Tree.fork t247 Tree.nil
private def t249 := Tree.fork t221 t248
private def t250 := Tree.fork t240 t249
private def t251 := Tree.fork t223 t250
private def t252 := Tree.fork t92 Tree.nil
private def t253 := Tree.fork t252 Tree.nil
private def t254 := Tree.fork t253 Tree.nil
private def t255 := Tree.fork t87 t97
private def t256 := Tree.fork t255 Tree.nil
private def t257 := Tree.fork t256 Tree.nil
private def t258 := Tree.fork t257 Tree.nil
private def t259 := Tree.fork t258 Tree.nil
private def t260 := Tree.fork t259 Tree.nil
private def t261 := Tree.fork t260 Tree.nil
private def t262 := Tree.fork t261 Tree.nil
private def t263 := Tree.fork t254 t262
private def t264 := Tree.fork t263 Tree.nil
private def t265 := Tree.fork t264 Tree.nil
private def t266 := Tree.fork t265 Tree.nil
private def t267 := Tree.fork t266 Tree.nil
private def t268 := Tree.fork t267 t221
private def t269 := Tree.fork t268 t249
private def t270 := Tree.fork t102 Tree.nil
private def t271 := Tree.fork t270 Tree.nil
private def t272 := Tree.fork t271 Tree.nil
private def t273 := Tree.fork t272 Tree.nil
private def t274 := Tree.fork t273 Tree.nil
private def t275 := Tree.fork t274 Tree.nil
private def t276 := Tree.fork t275 Tree.nil
private def t277 := Tree.fork t276 Tree.nil
private def t278 := Tree.fork t248 t277
private def t279 := Tree.fork t249 t278
private def t280 := Tree.fork t269 t279
private def t281 := Tree.fork t251 t280
private def t282 := Tree.fork t111 Tree.nil
private def t283 := Tree.fork t282 Tree.nil
private def t284 := Tree.fork t283 Tree.nil
private def t285 := Tree.fork t284 Tree.nil
private def t286 := Tree.fork t107 t98
private def t287 := Tree.fork t286 Tree.nil
private def t288 := Tree.fork t287 Tree.nil
private def t289 := Tree.fork t288 Tree.nil
private def t290 := Tree.fork t289 Tree.nil
private def t291 := Tree.fork t290 Tree.nil
private def t292 := Tree.fork t291 Tree.nil
private def t293 := Tree.fork t292 Tree.nil
private def t294 := Tree.fork t285 t293
private def t295 := Tree.fork t294 Tree.nil
private def t296 := Tree.fork t295 Tree.nil
private def t297 := Tree.fork t296 Tree.nil
private def t298 := Tree.fork t297 t221
private def t299 := Tree.fork t298 t249
private def t300 := Tree.fork t299 t279
private def t301 := Tree.fork t122 Tree.nil
private def t302 := Tree.fork t301 Tree.nil
private def t303 := Tree.fork t302 Tree.nil
private def t304 := Tree.fork t303 Tree.nil
private def t305 := Tree.fork t304 Tree.nil
private def t306 := Tree.fork t305 Tree.nil
private def t307 := Tree.fork t306 Tree.nil
private def t308 := Tree.fork t307 Tree.nil
private def t309 := Tree.fork t277 t308
private def t310 := Tree.fork t278 t309
private def t311 := Tree.fork t279 t310
private def t312 := Tree.fork t300 t311
private def t313 := Tree.fork t281 t312
private def t314 := Tree.fork t131 Tree.nil
private def t315 := Tree.fork t314 Tree.nil
private def t316 := Tree.fork t315 Tree.nil
private def t317 := Tree.fork t316 Tree.nil
private def t318 := Tree.fork t317 Tree.nil
private def t319 := Tree.fork t128 t99
private def t320 := Tree.fork t319 Tree.nil
private def t321 := Tree.fork t320 Tree.nil
private def t322 := Tree.fork t321 Tree.nil
private def t323 := Tree.fork t322 Tree.nil
private def t324 := Tree.fork t323 Tree.nil
private def t325 := Tree.fork t324 Tree.nil
private def t326 := Tree.fork t325 Tree.nil
private def t327 := Tree.fork t318 t326
private def t328 := Tree.fork t327 Tree.nil
private def t329 := Tree.fork t328 Tree.nil
private def t330 := Tree.fork t329 t221
private def t331 := Tree.fork t330 t249
private def t332 := Tree.fork t331 t279
private def t333 := Tree.fork t332 t311
private def t334 := Tree.fork t143 Tree.nil
private def t335 := Tree.fork t334 Tree.nil
private def t336 := Tree.fork t335 Tree.nil
private def t337 := Tree.fork t336 Tree.nil
private def t338 := Tree.fork t337 Tree.nil
private def t339 := Tree.fork t338 Tree.nil
private def t340 := Tree.fork t339 Tree.nil
private def t341 := Tree.fork t340 Tree.nil
private def t342 := Tree.fork t308 t341
private def t343 := Tree.fork t309 t342
private def t344 := Tree.fork t310 t343
private def t345 := Tree.fork t311 t344
private def t346 := Tree.fork t333 t345
private def t347 := Tree.fork t313 t346
private def t348 := Tree.fork t152 Tree.nil
private def t349 := Tree.fork t348 Tree.nil
private def t350 := Tree.fork t349 Tree.nil
private def t351 := Tree.fork t350 Tree.nil
private def t352 := Tree.fork t351 Tree.nil
private def t353 := Tree.fork t352 Tree.nil
private def t354 := Tree.fork t150 t100
private def t355 := Tree.fork t354 Tree.nil
private def t356 := Tree.fork t355 Tree.nil
private def t357 := Tree.fork t356 Tree.nil
private def t358 := Tree.fork t357 Tree.nil
private def t359 := Tree.fork t358 Tree.nil
private def t360 := Tree.fork t359 Tree.nil
private def t361 := Tree.fork t360 Tree.nil
private def t362 := Tree.fork t353 t361
private def t363 := Tree.fork t362 Tree.nil
private def t364 := Tree.fork t363 t221
private def t365 := Tree.fork t364 t249
private def t366 := Tree.fork t365 t279
private def t367 := Tree.fork t366 t311
private def t368 := Tree.fork t367 t345
private def t369 := Tree.fork t341 t341
private def t370 := Tree.fork t342 t369
private def t371 := Tree.fork t343 t370
private def t372 := Tree.fork t344 t371
private def t373 := Tree.fork t345 t372
private def t374 := Tree.fork t368 t373
private def t375 := Tree.fork t347 t374
private def t376 := Tree.fork t166 Tree.nil
private def t377 := Tree.fork t376 Tree.nil
private def t378 := Tree.fork t377 Tree.nil
private def t379 := Tree.fork t378 Tree.nil
private def t380 := Tree.fork t379 Tree.nil
private def t381 := Tree.fork t380 Tree.nil
private def t382 := Tree.fork t381 Tree.nil
private def t383 := Tree.fork t165 t101
private def t384 := Tree.fork t383 Tree.nil
private def t385 := Tree.fork t384 Tree.nil
private def t386 := Tree.fork t385 Tree.nil
private def t387 := Tree.fork t386 Tree.nil
private def t388 := Tree.fork t387 Tree.nil
private def t389 := Tree.fork t388 Tree.nil
private def t390 := Tree.fork t389 Tree.nil
private def t391 := Tree.fork t382 t390
private def t392 := Tree.fork t391 t221
private def t393 := Tree.fork t392 t249
private def t394 := Tree.fork t393 t279
private def t395 := Tree.fork t394 t311
private def t396 := Tree.fork t395 t345
private def t397 := Tree.fork t396 t373
private def t398 := Tree.fork t341 t308
private def t399 := Tree.fork t369 t398
private def t400 := Tree.fork t370 t399
private def t401 := Tree.fork t371 t400
private def t402 := Tree.fork t372 t401
private def t403 := Tree.fork t373 t402
private def t404 := Tree.fork t397 t403
private def t405 := Tree.fork t375 t404
private def t406 := Tree.leaf 0
private def t407 := Tree.fork t7 t406
private def t408 := Tree.fork t407 Tree.nil
private def t409 := Tree.fork t408 Tree.nil
private def t410 := Tree.fork t409 Tree.nil
private def t411 := Tree.fork t410 Tree.nil
private def t412 := Tree.fork t411 Tree.nil
private def t413 := Tree.fork t412 Tree.nil
private def t414 := Tree.fork t413 Tree.nil
private def t415 := Tree.fork t188 t414
private def t416 := Tree.fork t415 Tree.nil
private def t417 := Tree.fork t416 Tree.nil
private def t418 := Tree.fork t417 Tree.nil
private def t419 := Tree.fork t418 Tree.nil
private def t420 := Tree.fork t419 Tree.nil
private def t421 := Tree.fork t420 Tree.nil
private def t422 := Tree.fork t421 Tree.nil
private def t423 := Tree.fork t196 t422
private def t424 := Tree.fork t423 Tree.nil
private def t425 := Tree.fork t424 Tree.nil
private def t426 := Tree.fork t425 Tree.nil
private def t427 := Tree.fork t426 Tree.nil
private def t428 := Tree.fork t427 Tree.nil
private def t429 := Tree.fork t428 Tree.nil
private def t430 := Tree.fork t429 Tree.nil
private def t431 := Tree.fork t405 t430
private def t432 := Tree.fork t213 Tree.nil
private def t433 := Tree.fork t406 Tree.nil
private def t434 := Tree.fork t95 t433
private def t435 := Tree.fork t434 Tree.nil
private def t436 := Tree.fork t435 Tree.nil
private def t437 := Tree.fork t436 Tree.nil
private def t438 := Tree.fork t437 Tree.nil
private def t439 := Tree.fork t438 Tree.nil
private def t440 := Tree.fork t439 Tree.nil
private def t441 := Tree.fork t440 Tree.nil
private def t442 := Tree.fork t206 t441
private def t443 := Tree.fork t442 Tree.nil
private def t444 := Tree.fork t443 Tree.nil
private def t445 := Tree.fork t444 Tree.nil
private def t446 := Tree.fork t445 Tree.nil
private def t447 := Tree.fork t446 Tree.nil
private def t448 := Tree.fork t447 Tree.nil
private def t449 := Tree.fork t448 Tree.nil
private def t450 := Tree.fork t432 t449
private def t451 := Tree.fork t450 Tree.nil
private def t452 := Tree.fork t451 Tree.nil
private def t453 := Tree.fork t452 Tree.nil
private def t454 := Tree.fork t453 Tree.nil
private def t455 := Tree.fork t454 Tree.nil
private def t456 := Tree.fork t455 Tree.nil
private def t457 := Tree.fork t221 Tree.nil
private def t458 := Tree.fork t457 Tree.nil
private def t459 := Tree.fork t458 Tree.nil
private def t460 := Tree.fork t459 Tree.nil
private def t461 := Tree.fork t460 Tree.nil
private def t462 := Tree.fork t461 Tree.nil
private def t463 := Tree.fork t462 Tree.nil
private def t464 := Tree.fork t463 Tree.nil
private def t465 := Tree.fork t456 t464
private def t466 := Tree.fork t431 t465
private def t467 := Tree.fork t239 Tree.nil
private def t468 := Tree.fork t467 Tree.nil
private def t469 := Tree.fork t433 Tree.nil
private def t470 := Tree.fork t96 t469
private def t471 := Tree.fork t470 Tree.nil
private def t472 := Tree.fork t471 Tree.nil
private def t473 := Tree.fork t472 Tree.nil
private def t474 := Tree.fork t473 Tree.nil
private def t475 := Tree.fork t474 Tree.nil
private def t476 := Tree.fork t475 Tree.nil
private def t477 := Tree.fork t476 Tree.nil
private def t478 := Tree.fork t233 t477
private def t479 := Tree.fork t478 Tree.nil
private def t480 := Tree.fork t479 Tree.nil
private def t481 := Tree.fork t480 Tree.nil
private def t482 := Tree.fork t481 Tree.nil
private def t483 := Tree.fork t482 Tree.nil
private def t484 := Tree.fork t483 Tree.nil
private def t485 := Tree.fork t484 Tree.nil
private def t486 := Tree.fork t468 t485
private def t487 := Tree.fork t486 Tree.nil
private def t488 := Tree.fork t487 Tree.nil
private def t489 := Tree.fork t488 Tree.nil
private def t490 := Tree.fork t489 Tree.nil
private def t491 := Tree.fork t490 Tree.nil
private def t492 := Tree.fork t491 t464
private def t493 := Tree.fork t248 Tree.nil
private def t494 := Tree.fork t493 Tree.nil
private def t495 := Tree.fork t494 Tree.nil
private def t496 := Tree.fork t495 Tree.nil
private def t497 := Tree.fork t496 Tree.nil
private def t498 := Tree.fork t497 Tree.nil
private def t499 := Tree.fork t498 Tree.nil
private def t500 := Tree.fork t499 Tree.nil
private def t501 := Tree.fork t464 t500
private def t502 := Tree.fork t492 t501
private def t503 := Tree.fork t466 t502
private def t504 := Tree.fork t267 Tree.nil
private def t505 := Tree.fork t504 Tree.nil
private def t506 := Tree.fork t505 Tree.nil
private def t507 := Tree.fork t469 Tree.nil
private def t508 := Tree.fork t97 t507
private def t509 := Tree.fork t508 Tree.nil
private def t510 := Tree.fork t509 Tree.nil
private def t511 := Tree.fork t510 Tree.nil
private def t512 := Tree.fork t511 Tree.nil
private def t513 := Tree.fork t512 Tree.nil
private def t514 := Tree.fork t513 Tree.nil
private def t515 := Tree.fork t514 Tree.nil
private def t516 := Tree.fork t262 t515
private def t517 := Tree.fork t516 Tree.nil
private def t518 := Tree.fork t517 Tree.nil
private def t519 := Tree.fork t518 Tree.nil
private def t520 := Tree.fork t519 Tree.nil
private def t521 := Tree.fork t520 Tree.nil
private def t522 := Tree.fork t521 Tree.nil
private def t523 := Tree.fork t522 Tree.nil
private def t524 := Tree.fork t506 t523
private def t525 := Tree.fork t524 Tree.nil
private def t526 := Tree.fork t525 Tree.nil
private def t527 := Tree.fork t526 Tree.nil
private def t528 := Tree.fork t527 Tree.nil
private def t529 := Tree.fork t528 t464
private def t530 := Tree.fork t529 t501
private def t531 := Tree.fork t277 Tree.nil
private def t532 := Tree.fork t531 Tree.nil
private def t533 := Tree.fork t532 Tree.nil
private def t534 := Tree.fork t533 Tree.nil
private def t535 := Tree.fork t534 Tree.nil
private def t536 := Tree.fork t535 Tree.nil
private def t537 := Tree.fork t536 Tree.nil
private def t538 := Tree.fork t537 Tree.nil
private def t539 := Tree.fork t500 t538
private def t540 := Tree.fork t501 t539
private def t541 := Tree.fork t530 t540
private def t542 := Tree.fork t503 t541
private def t543 := Tree.fork t297 Tree.nil
private def t544 := Tree.fork t543 Tree.nil
private def t545 := Tree.fork t544 Tree.nil
private def t546 := Tree.fork t545 Tree.nil
private def t547 := Tree.fork t507 Tree.nil
private def t548 := Tree.fork t98 t547
private def t549 := Tree.fork t548 Tree.nil
private def t550 := Tree.fork t549 Tree.nil
private def t551 := Tree.fork t550 Tree.nil
private def t552 := Tree.fork t551 Tree.nil
private def t553 := Tree.fork t552 Tree.nil
private def t554 := Tree.fork t553 Tree.nil
private def t555 := Tree.fork t554 Tree.nil
private def t556 := Tree.fork t293 t555
private def t557 := Tree.fork t556 Tree.nil
private def t558 := Tree.fork t557 Tree.nil
private def t559 := Tree.fork t558 Tree.nil
private def t560 := Tree.fork t559 Tree.nil
private def t561 := Tree.fork t560 Tree.nil
private def t562 := Tree.fork t561 Tree.nil
private def t563 := Tree.fork t562 Tree.nil
private def t564 := Tree.fork t546 t563
private def t565 := Tree.fork t564 Tree.nil
private def t566 := Tree.fork t565 Tree.nil
private def t567 := Tree.fork t566 Tree.nil
private def t568 := Tree.fork t567 t464
private def t569 := Tree.fork t568 t501
private def t570 := Tree.fork t569 t540
private def t571 := Tree.fork t308 Tree.nil
private def t572 := Tree.fork t571 Tree.nil
private def t573 := Tree.fork t572 Tree.nil
private def t574 := Tree.fork t573 Tree.nil
private def t575 := Tree.fork t574 Tree.nil
private def t576 := Tree.fork t575 Tree.nil
private def t577 := Tree.fork t576 Tree.nil
private def t578 := Tree.fork t577 Tree.nil
private def t579 := Tree.fork t538 t578
private def t580 := Tree.fork t539 t579
private def t581 := Tree.fork t540 t580
private def t582 := Tree.fork t570 t581
private def t583 := Tree.fork t542 t582
private def t584 := Tree.fork t329 Tree.nil
private def t585 := Tree.fork t584 Tree.nil
private def t586 := Tree.fork t585 Tree.nil
private def t587 := Tree.fork t586 Tree.nil
private def t588 := Tree.fork t587 Tree.nil
private def t589 := Tree.fork t547 Tree.nil
private def t590 := Tree.fork t99 t589
private def t591 := Tree.fork t590 Tree.nil
private def t592 := Tree.fork t591 Tree.nil
private def t593 := Tree.fork t592 Tree.nil
private def t594 := Tree.fork t593 Tree.nil
private def t595 := Tree.fork t594 Tree.nil
private def t596 := Tree.fork t595 Tree.nil
private def t597 := Tree.fork t596 Tree.nil
private def t598 := Tree.fork t326 t597
private def t599 := Tree.fork t598 Tree.nil
private def t600 := Tree.fork t599 Tree.nil
private def t601 := Tree.fork t600 Tree.nil
private def t602 := Tree.fork t601 Tree.nil
private def t603 := Tree.fork t602 Tree.nil
private def t604 := Tree.fork t603 Tree.nil
private def t605 := Tree.fork t604 Tree.nil
private def t606 := Tree.fork t588 t605
private def t607 := Tree.fork t606 Tree.nil
private def t608 := Tree.fork t607 Tree.nil
private def t609 := Tree.fork t608 t464
private def t610 := Tree.fork t609 t501
private def t611 := Tree.fork t610 t540
private def t612 := Tree.fork t611 t581
private def t613 := Tree.fork t341 Tree.nil
private def t614 := Tree.fork t613 Tree.nil
private def t615 := Tree.fork t614 Tree.nil
private def t616 := Tree.fork t615 Tree.nil
private def t617 := Tree.fork t616 Tree.nil
private def t618 := Tree.fork t617 Tree.nil
private def t619 := Tree.fork t618 Tree.nil
private def t620 := Tree.fork t619 Tree.nil
private def t621 := Tree.fork t578 t620
private def t622 := Tree.fork t579 t621
private def t623 := Tree.fork t580 t622
private def t624 := Tree.fork t581 t623
private def t625 := Tree.fork t612 t624
private def t626 := Tree.fork t583 t625
private def t627 := Tree.fork t363 Tree.nil
private def t628 := Tree.fork t627 Tree.nil
private def t629 := Tree.fork t628 Tree.nil
private def t630 := Tree.fork t629 Tree.nil
private def t631 := Tree.fork t630 Tree.nil
private def t632 := Tree.fork t631 Tree.nil
private def t633 := Tree.fork t589 Tree.nil
private def t634 := Tree.fork t100 t633
private def t635 := Tree.fork t634 Tree.nil
private def t636 := Tree.fork t635 Tree.nil
private def t637 := Tree.fork t636 Tree.nil
private def t638 := Tree.fork t637 Tree.nil
private def t639 := Tree.fork t638 Tree.nil
private def t640 := Tree.fork t639 Tree.nil
private def t641 := Tree.fork t640 Tree.nil
private def t642 := Tree.fork t361 t641
private def t643 := Tree.fork t642 Tree.nil
private def t644 := Tree.fork t643 Tree.nil
private def t645 := Tree.fork t644 Tree.nil
private def t646 := Tree.fork t645 Tree.nil
private def t647 := Tree.fork t646 Tree.nil
private def t648 := Tree.fork t647 Tree.nil
private def t649 := Tree.fork t648 Tree.nil
private def t650 := Tree.fork t632 t649
private def t651 := Tree.fork t650 Tree.nil
private def t652 := Tree.fork t651 t464
private def t653 := Tree.fork t652 t501
private def t654 := Tree.fork t653 t540
private def t655 := Tree.fork t654 t581
private def t656 := Tree.fork t655 t624
private def t657 := Tree.fork t620 t620
private def t658 := Tree.fork t621 t657
private def t659 := Tree.fork t622 t658
private def t660 := Tree.fork t623 t659
private def t661 := Tree.fork t624 t660
private def t662 := Tree.fork t656 t661
private def t663 := Tree.fork t626 t662
private def t664 := Tree.fork t391 Tree.nil
private def t665 := Tree.fork t664 Tree.nil
private def t666 := Tree.fork t665 Tree.nil
private def t667 := Tree.fork t666 Tree.nil
private def t668 := Tree.fork t667 Tree.nil
private def t669 := Tree.fork t668 Tree.nil
private def t670 := Tree.fork t669 Tree.nil
private def t671 := Tree.fork t633 Tree.nil
private def t672 := Tree.fork t101 t671
private def t673 := Tree.fork t672 Tree.nil
private def t674 := Tree.fork t673 Tree.nil
private def t675 := Tree.fork t674 Tree.nil
private def t676 := Tree.fork t675 Tree.nil
private def t677 := Tree.fork t676 Tree.nil
private def t678 := Tree.fork t677 Tree.nil
private def t679 := Tree.fork t678 Tree.nil
private def t680 := Tree.fork t390 t679
private def t681 := Tree.fork t680 Tree.nil
private def t682 := Tree.fork t681 Tree.nil
private def t683 := Tree.fork t682 Tree.nil
private def t684 := Tree.fork t683 Tree.nil
private def t685 := Tree.fork t684 Tree.nil
private def t686 := Tree.fork t685 Tree.nil
private def t687 := Tree.fork t686 Tree.nil
private def t688 := Tree.fork t670 t687
private def t689 := Tree.fork t688 t464
private def t690 := Tree.fork t689 t501
private def t691 := Tree.fork t690 t540
private def t692 := Tree.fork t691 t581
private def t693 := Tree.fork t692 t624
private def t694 := Tree.fork t693 t661
private def t695 := Tree.fork t620 t578
private def t696 := Tree.fork t657 t695
private def t697 := Tree.fork t658 t696
private def t698 := Tree.fork t659 t697
private def t699 := Tree.fork t660 t698
private def t700 := Tree.fork t661 t699
private def t701 := Tree.fork t694 t700
private def t702 := Tree.fork t663 t701

/- Subscripts record decisions from the root, 0 for exclude and 1 for
   include. Each terminal equality checks a whole subtree of search. -/
private def s0 := child root false
private def s00 := child s0 false
private def s000 := child s00 false
private def s0000 := child s000 false
private def s00000 := child s0000 false
private def s000000 := child s00000 false
private def s0000000 := child s000000 false
private def s00000000 := child s0000000 false
private def s000000000 := child s00000000 false
private def s0000000000 := child s000000000 false
private def s00000000000 := child s0000000000 false
private def s000000000000 := child s00000000000 false
private def s0000000000000 := child s000000000000 false
private def s00000000000000 := child s0000000000000 false
private def s000000000000000 := child s00000000000000 false
private def s0000000000000000 := child s000000000000000 false
private def s00000000000000000 := child s0000000000000000 false
private def s000000000000000000 := child s00000000000000000 false
private theorem b000000000000000000_ok : blocks s000000000000000000 = expand t149 := by decide +kernel

private def s000000000000000001 := child s00000000000000000 true
private theorem b000000000000000001_ok : blocks s000000000000000001 = expand t163 := by decide +kernel

private theorem b00000000000000000_ok : blocks s00000000000000000 = expand t164 :=
  splitBlocks s00000000000000000 (by decide) b000000000000000000_ok b000000000000000001_ok

private def s00000000000000001 := child s0000000000000000 true
private def s000000000000000010 := child s00000000000000001 false
private theorem b000000000000000010_ok : blocks s000000000000000010 = expand t172 := by decide +kernel

private def s000000000000000011 := child s00000000000000001 true
private theorem b000000000000000011_ok : blocks s000000000000000011 = expand t178 := by decide +kernel

private theorem b00000000000000001_ok : blocks s00000000000000001 = expand t179 :=
  splitBlocks s00000000000000001 (by decide) b000000000000000010_ok b000000000000000011_ok

private theorem b0000000000000000_ok : blocks s0000000000000000 = expand t180 :=
  splitBlocks s0000000000000000 (by decide) b00000000000000000_ok b00000000000000001_ok

private def s0000000000000001 := child s000000000000000 true
private theorem b0000000000000001_ok : blocks s0000000000000001 = expand t196 := by decide +kernel

private theorem b000000000000000_ok : blocks s000000000000000 = expand t197 :=
  splitBlocks s000000000000000 (by decide) b0000000000000000_ok b0000000000000001_ok

private def s000000000000001 := child s00000000000000 true
private theorem b000000000000001_ok : blocks s000000000000001 = expand t222 := by decide +kernel

private theorem b00000000000000_ok : blocks s00000000000000 = expand t223 :=
  splitBlocks s00000000000000 (by decide) b000000000000000_ok b000000000000001_ok

private def s00000000000001 := child s0000000000000 true
private theorem b00000000000001_ok : blocks s00000000000001 = expand t250 := by decide +kernel

private theorem b0000000000000_ok : blocks s0000000000000 = expand t251 :=
  splitBlocks s0000000000000 (by decide) b00000000000000_ok b00000000000001_ok

private def s0000000000001 := child s000000000000 true
private theorem b0000000000001_ok : blocks s0000000000001 = expand t280 := by decide +kernel

private theorem b000000000000_ok : blocks s000000000000 = expand t281 :=
  splitBlocks s000000000000 (by decide) b0000000000000_ok b0000000000001_ok

private def s000000000001 := child s00000000000 true
private theorem b000000000001_ok : blocks s000000000001 = expand t312 := by decide +kernel

private theorem b00000000000_ok : blocks s00000000000 = expand t313 :=
  splitBlocks s00000000000 (by decide) b000000000000_ok b000000000001_ok

private def s00000000001 := child s0000000000 true
private theorem b00000000001_ok : blocks s00000000001 = expand t346 := by decide +kernel

private theorem b0000000000_ok : blocks s0000000000 = expand t347 :=
  splitBlocks s0000000000 (by decide) b00000000000_ok b00000000001_ok

private def s0000000001 := child s000000000 true
private def s00000000010 := child s0000000001 false
private theorem b00000000010_ok : blocks s00000000010 = expand t368 := by decide +kernel

private def s00000000011 := child s0000000001 true
private theorem b00000000011_ok : blocks s00000000011 = expand t373 := by decide +kernel

private theorem b0000000001_ok : blocks s0000000001 = expand t374 :=
  splitBlocks s0000000001 (by decide) b00000000010_ok b00000000011_ok

private theorem b000000000_ok : blocks s000000000 = expand t375 :=
  splitBlocks s000000000 (by decide) b0000000000_ok b0000000001_ok

private def s000000001 := child s00000000 true
private def s0000000010 := child s000000001 false
private def s00000000100 := child s0000000010 false
private theorem b00000000100_ok : blocks s00000000100 = expand t396 := by decide +kernel

private def s00000000101 := child s0000000010 true
private theorem b00000000101_ok : blocks s00000000101 = expand t373 := by decide +kernel

private theorem b0000000010_ok : blocks s0000000010 = expand t397 :=
  splitBlocks s0000000010 (by decide) b00000000100_ok b00000000101_ok

private def s0000000011 := child s000000001 true
private def s00000000110 := child s0000000011 false
private theorem b00000000110_ok : blocks s00000000110 = expand t373 := by decide +kernel

private def s00000000111 := child s0000000011 true
private theorem b00000000111_ok : blocks s00000000111 = expand t402 := by decide +kernel

private theorem b0000000011_ok : blocks s0000000011 = expand t403 :=
  splitBlocks s0000000011 (by decide) b00000000110_ok b00000000111_ok

private theorem b000000001_ok : blocks s000000001 = expand t404 :=
  splitBlocks s000000001 (by decide) b0000000010_ok b0000000011_ok

private theorem b00000000_ok : blocks s00000000 = expand t405 :=
  splitBlocks s00000000 (by decide) b000000000_ok b000000001_ok

private def s00000001 := child s0000000 true
private theorem b00000001_ok : blocks s00000001 = expand t430 := by decide +kernel

private theorem b0000000_ok : blocks s0000000 = expand t431 :=
  splitBlocks s0000000 (by decide) b00000000_ok b00000001_ok

private def s0000001 := child s000000 true
private theorem b0000001_ok : blocks s0000001 = expand t465 := by decide +kernel

private theorem b000000_ok : blocks s000000 = expand t466 :=
  splitBlocks s000000 (by decide) b0000000_ok b0000001_ok

private def s000001 := child s00000 true
private theorem b000001_ok : blocks s000001 = expand t502 := by decide +kernel

private theorem b00000_ok : blocks s00000 = expand t503 :=
  splitBlocks s00000 (by decide) b000000_ok b000001_ok

private def s00001 := child s0000 true
private theorem b00001_ok : blocks s00001 = expand t541 := by decide +kernel

private theorem b0000_ok : blocks s0000 = expand t542 :=
  splitBlocks s0000 (by decide) b00000_ok b00001_ok

private def s0001 := child s000 true
private theorem b0001_ok : blocks s0001 = expand t582 := by decide +kernel

private theorem b000_ok : blocks s000 = expand t583 :=
  splitBlocks s000 (by decide) b0000_ok b0001_ok

private def s001 := child s00 true
private theorem b001_ok : blocks s001 = expand t625 := by decide +kernel

private theorem b00_ok : blocks s00 = expand t626 :=
  splitBlocks s00 (by decide) b000_ok b001_ok

private def s01 := child s0 true
private def s010 := child s01 false
private theorem b010_ok : blocks s010 = expand t656 := by decide +kernel

private def s011 := child s01 true
private theorem b011_ok : blocks s011 = expand t661 := by decide +kernel

private theorem b01_ok : blocks s01 = expand t662 :=
  splitBlocks s01 (by decide) b010_ok b011_ok

private theorem b0_ok : blocks s0 = expand t663 :=
  splitBlocks s0 (by decide) b00_ok b01_ok

private def s1 := child root true
private def s10 := child s1 false
private def s100 := child s10 false
private theorem b100_ok : blocks s100 = expand t693 := by decide +kernel

private def s101 := child s10 true
private theorem b101_ok : blocks s101 = expand t661 := by decide +kernel

private theorem b10_ok : blocks s10 = expand t694 :=
  splitBlocks s10 (by decide) b100_ok b101_ok

private def s11 := child s1 true
private def s110 := child s11 false
private theorem b110_ok : blocks s110 = expand t661 := by decide +kernel

private def s111 := child s11 true
private theorem b111_ok : blocks s111 = expand t699 := by decide +kernel

private theorem b11_ok : blocks s11 = expand t700 :=
  splitBlocks s11 (by decide) b110_ok b111_ok

private theorem b1_ok : blocks s1 = expand t701 :=
  splitBlocks s1 (by decide) b10_ok b11_ok

private theorem b_ok : blocks root = expand t702 :=
  splitBlocks root (by decide) b0_ok b1_ok

private theorem pool_six : pool 6 = expand t702 := b_ok

/- These are all legal three-letter prefixes. Each result theorem
   checks the exact list of completions of the indicated prefix. -/
private def answer000 : List (List Nat) :=
    [[0, 0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 1, 2, 4, 4, 4, 4, 4, 4, 1, 2, 5, 5, 5, 5, 5, 5, 1, 2],
     [0, 0, 1, 0, 2, 3, 3, 3, 3, 3, 1, 3, 2, 4, 4, 4, 4, 4, 1, 4, 2, 5, 5, 5, 5, 5, 1, 5, 2],
     [0, 0, 1, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 4, 4, 4, 4, 4, 1, 2, 4, 5, 5, 5, 5, 5, 1, 2, 5],
     [0, 1, 0, 0, 2, 3, 3, 3, 3, 1, 3, 3, 2, 4, 4, 4, 4, 1, 4, 4, 2, 5, 5, 5, 5, 1, 5, 5, 2],
     [0, 1, 0, 2, 0, 3, 3, 3, 3, 1, 3, 2, 3, 4, 4, 4, 4, 1, 4, 2, 4, 5, 5, 5, 5, 1, 5, 2, 5],
     [0, 1, 2, 0, 0, 3, 3, 3, 3, 1, 2, 3, 3, 4, 4, 4, 4, 1, 2, 4, 4, 5, 5, 5, 5, 1, 2, 5, 5],
     [1, 0, 0, 0, 2, 3, 3, 3, 1, 3, 3, 3, 2, 4, 4, 4, 1, 4, 4, 4, 2, 5, 5, 5, 1, 5, 5, 5, 2],
     [1, 0, 0, 2, 0, 3, 3, 3, 1, 3, 3, 2, 3, 4, 4, 4, 1, 4, 4, 2, 4, 5, 5, 5, 1, 5, 5, 2, 5],
     [1, 0, 2, 0, 0, 3, 3, 3, 1, 3, 2, 3, 3, 4, 4, 4, 1, 4, 2, 4, 4, 5, 5, 5, 1, 5, 2, 5, 5],
     [1, 2, 0, 0, 0, 3, 3, 3, 1, 2, 3, 3, 3, 4, 4, 4, 1, 2, 4, 4, 4, 5, 5, 5, 1, 2, 5, 5, 5]]

private theorem result000 :
    fast 29 1 t699 t583 t583 t583 t583 t583 = answer000 := by
  decide +kernel

private def answer001 : List (List Nat) :=
    [[0, 0, 0, 0, 2, 3, 3, 1, 3, 3, 3, 3, 2, 4, 4, 1, 4, 4, 4, 4, 2, 5, 5, 1, 5, 5, 5, 5, 2],
     [0, 0, 0, 2, 0, 3, 3, 1, 3, 3, 3, 2, 3, 4, 4, 1, 4, 4, 4, 2, 4, 5, 5, 1, 5, 5, 5, 2, 5],
     [0, 0, 2, 0, 0, 3, 3, 1, 3, 3, 2, 3, 3, 4, 4, 1, 4, 4, 2, 4, 4, 5, 5, 1, 5, 5, 2, 5, 5],
     [0, 2, 0, 0, 0, 3, 3, 1, 3, 2, 3, 3, 3, 4, 4, 1, 4, 2, 4, 4, 4, 5, 5, 1, 5, 2, 5, 5, 5],
     [2, 0, 0, 0, 0, 3, 3, 1, 2, 3, 3, 3, 3, 4, 4, 1, 2, 4, 4, 4, 4, 5, 5, 1, 2, 5, 5, 5, 5]]

private theorem result001 :
    fast 29 2 t661 t625 t583 t583 t583 t583 = answer001 := by
  decide +kernel

private def answer00 :=
    answer000.map (0 :: ·) ++
      (answer001.map (1 :: ·) ++ [])

private theorem step00 (g : Runner) :
    step g 1 t700 t626 t626 t626 t626 t626 =
    (g 1 t699 t583 t583 t583 t583 t583).map (0 :: ·) ++
      ((g 2 t661 t625 t583 t583 t583 t583).map (1 :: ·) ++
      []) := by rfl

private theorem result00 :
    fast 30 1 t700 t626 t626 t626 t626 t626 = answer00 := by
  rw [fast, step00, result000, result001]
  rfl

private def answer010 : List (List Nat) :=
    [[0, 0, 0, 0, 2, 3, 1, 3, 3, 3, 3, 3, 2, 4, 1, 4, 4, 4, 4, 4, 2, 5, 1, 5, 5, 5, 5, 5, 2],
     [0, 0, 0, 2, 0, 3, 1, 3, 3, 3, 3, 2, 3, 4, 1, 4, 4, 4, 4, 2, 4, 5, 1, 5, 5, 5, 5, 2, 5],
     [0, 0, 2, 0, 0, 3, 1, 3, 3, 3, 2, 3, 3, 4, 1, 4, 4, 4, 2, 4, 4, 5, 1, 5, 5, 5, 2, 5, 5],
     [0, 2, 0, 0, 0, 3, 1, 3, 3, 2, 3, 3, 3, 4, 1, 4, 4, 2, 4, 4, 4, 5, 1, 5, 5, 2, 5, 5, 5],
     [2, 0, 0, 0, 0, 3, 1, 3, 2, 3, 3, 3, 3, 4, 1, 4, 2, 4, 4, 4, 4, 5, 1, 5, 2, 5, 5, 5, 5]]

private theorem result010 :
    fast 29 2 t661 t656 t583 t583 t583 t583 = answer010 := by
  decide +kernel

private def answer011 : List (List Nat) :=
    [[1, 1, 1, 1, 2, 0, 3, 3, 3, 3, 3, 3, 2, 0, 4, 4, 4, 4, 4, 4, 2, 0, 5, 5, 5, 5, 5, 5, 2],
     [1, 1, 1, 2, 1, 0, 3, 3, 3, 3, 3, 2, 3, 0, 4, 4, 4, 4, 4, 2, 4, 0, 5, 5, 5, 5, 5, 2, 5],
     [1, 1, 2, 1, 1, 0, 3, 3, 3, 3, 2, 3, 3, 0, 4, 4, 4, 4, 2, 4, 4, 0, 5, 5, 5, 5, 2, 5, 5],
     [1, 2, 1, 1, 1, 0, 3, 3, 3, 2, 3, 3, 3, 0, 4, 4, 4, 2, 4, 4, 4, 0, 5, 5, 5, 2, 5, 5, 5],
     [2, 1, 1, 1, 1, 0, 3, 3, 2, 3, 3, 3, 3, 0, 4, 4, 2, 4, 4, 4, 4, 0, 5, 5, 2, 5, 5, 5, 5]]

private theorem result011 :
    fast 29 2 t693 t661 t583 t583 t583 t583 = answer011 := by
  decide +kernel

private def answer012 : List (List Nat) :=
    [[0, 0, 0, 0, 0, 3, 1, 2, 3, 3, 3, 3, 3, 4, 1, 2, 4, 4, 4, 4, 4, 5, 1, 2, 5, 5, 5, 5, 5],
     [1, 1, 1, 1, 1, 0, 3, 2, 3, 3, 3, 3, 3, 0, 4, 2, 4, 4, 4, 4, 4, 0, 5, 2, 5, 5, 5, 5, 5],
     [2, 2, 2, 2, 2, 0, 1, 3, 3, 3, 3, 3, 3, 0, 1, 4, 4, 4, 4, 4, 4, 0, 1, 5, 5, 5, 5, 5, 5]]

private theorem result012 :
    fast 29 3 t693 t656 t625 t583 t583 t583 = answer012 := by
  decide +kernel

private def answer01 :=
    answer010.map (0 :: ·) ++
      (answer011.map (1 :: ·) ++
      (answer012.map (2 :: ·) ++ []))

private theorem step01 (g : Runner) :
    step g 2 t694 t662 t626 t626 t626 t626 =
    (g 2 t661 t656 t583 t583 t583 t583).map (0 :: ·) ++
      ((g 2 t693 t661 t583 t583 t583 t583).map (1 :: ·) ++
      ((g 3 t693 t656 t625 t583 t583 t583).map (2 :: ·) ++
      [])) := by rfl

private theorem result01 :
    fast 30 2 t694 t662 t626 t626 t626 t626 = answer01 := by
  rw [fast, step01, result010, result011, result012]
  rfl

private def answer0 :=
    answer00.map (0 :: ·) ++
      (answer01.map (1 :: ·) ++ [])

private theorem step0 (g : Runner) :
    step g 1 t701 t663 t663 t663 t663 t663 =
    (g 1 t700 t626 t626 t626 t626 t626).map (0 :: ·) ++
      ((g 2 t694 t662 t626 t626 t626 t626).map (1 :: ·) ++
      []) := by rfl

private theorem result0 :
    fast 31 1 t701 t663 t663 t663 t663 t663 = answer0 := by
  rw [fast, step0, result00, result01]
  rfl

private def answerRoot :=
    answer0.map (0 :: ·) ++ []

private theorem stepRoot (g : Runner) :
    step g 0 t702 t702 t702 t702 t702 t702 =
    (g 1 t701 t663 t663 t663 t663 t663).map (0 :: ·) ++
      [] := by rfl

private theorem resultRoot :
    fast 32 0 t702 t702 t702 t702 t702 t702 = answerRoot := by
  rw [fast, stepRoot, result0]
  rfl

private theorem checked_four : checked 4 = true := by decide +kernel
private theorem checked_eight : checked 8 = true := by decide +kernel

private theorem checked_six : checked 6 = true := by
  unfold checked nearWords
  rw [pool_six]
  change checkWords 6 (walk 6 32 0 [expand t702, expand t702, expand t702, expand t702, expand t702, expand t702]) = true
  rw [fast_eq, resultRoot]
  decide +kernel

end

private theorem verified : [4, 6, 8].all checked = true := by
  simp [checked_four, checked_six, checked_eight]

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
