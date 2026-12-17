import GraphicKL.ColumnCharges

namespace GraphicKL.CoreBlockSearch
open PartitionSums

abbrev vertices := List.range 32

def price (k : Nat) : Int :=
  if k = 4 then 12 else if k = 6 then 6 else 4

def offset (k : Nat) : Int :=
  if k = 4 then 68 else if k = 6 then 24 else 16

def budget (k : Nat) : Int :=
  if k = 6 then 15 else if k = 4 then 3 else 5

def cost (v w : Nat) : Nat :=
  pageCount (v, w) / 32

private def pairs : List Nat → List Edge
  | [] => []
  | v :: vs => vs.map (fun w => (v, w)) ++ pairs vs

section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem edges : pairs vertices = corePairs := rfl

end

def linear (X : Nat → Bool) (h : Nat → Int)
    (xs : List Nat) : Int :=
  (xs.map fun v => if X v then h v else 0).sum

def energy (X : Nat → Bool) (xs : List Nat) : Nat :=
  mass
    (fun e => if X e.1 && X e.2 then cost e.1 e.2 else 0)
    (pairs xs)

def score (k : Nat) (X : Nat → Bool) : Int :=
  offset k + linear X (fun _ => -price k) vertices +
    (energy X vertices : Int)

private def bump (h : Nat → Int) (v w : Nat) :=
  h w + (cost v w : Int)

private def floorSum (h : Nat → Int) (vs : List Nat) : Int :=
  (vs.map (fun v => min 0 (h v))).sum

private theorem floor_lower (X : Nat → Bool)
    (h : Nat → Int) (xs : List Nat) :
    floorSum h xs ≤ linear X h xs := by
  induction xs with
  | nil =>
    simp [linear, floorSum]
  | cons v vs ih =>
    change min 0 (h v) + floorSum h vs ≤
      (if X v then h v else 0) + linear X h vs
    refine Int.add_le_add ?_ ih
    cases hv : X v
    · simpa [hv] using (Int.min_le_left 0 (h v))
    · simpa [hv] using (Int.min_le_right 0 (h v))

private theorem insert_price (X : Nat → Bool)
    (h : Nat → Int) (v : Nat) (vs : List Nat) :
    linear X (bump h v) vs =
      linear X h vs +
        (mass (fun w => if X w then cost v w else 0) vs : Int) := by
  induction vs with
  | nil =>
    simp [linear, mass]
  | cons w ws ih =>
    change
      (if X w then bump h v w else 0) +
          linear X (bump h v) ws =
        ((if X w then h w else 0) + linear X h ws) +
          (((if X w then cost v w else 0) +
            mass (fun u => if X u then cost v u else 0) ws
            : Nat) : Int)
    rw [ih]
    cases hw : X w <;>
      simp [bump, Int.natCast_add] <;>
      ac_rfl

private theorem sum_map_zeros {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [ih]

private theorem energy_cons (X : Nat → Bool)
    (v : Nat) (vs : List Nat) :
    energy X (v :: vs) =
      (if X v then
        mass (fun w => if X w then cost v w else 0) vs
       else 0) +
      energy X vs := by
  cases hv : X v
  · simp [energy, pairs, mass, List.map_map,
      Function.comp_def, hv] <;>
      exact sum_map_zeros vs
  · simp [energy, pairs, mass, List.map_map,
      Function.comp_def, hv]

/-- The sum of the remaining negative prices is a lower bound
for every completion, since all pair costs are nonnegative. -/
private theorem completion_lower (X : Nat → Bool)
    (h : Nat → Int) (z : Int) (xs : List Nat) :
    z + floorSum h xs ≤
      z + linear X h xs + (energy X xs : Int) := by
  calc
    z + floorSum h xs ≤ z + linear X h xs :=
      Int.add_le_add (Int.le_refl _) (floor_lower X h xs)
    _ ≤ z + linear X h xs + (energy X xs : Int) :=
      Int.le_add_of_nonneg_right (Int.natCast_nonneg _)

private theorem total_false (X : Nat → Bool)
    (h : Nat → Int) (z : Int) (v : Nat) (vs : List Nat)
    (hv : X v = false) :
    z + linear X h (v :: vs) + (energy X (v :: vs) : Int) =
      z + linear X h vs + (energy X vs : Int) := by
  rw [energy_cons]
  simp [linear, hv]

private theorem total_true (X : Nat → Bool)
    (h : Nat → Int) (z : Int) (v : Nat) (vs : List Nat)
    (hv : X v = true) :
    z + linear X h (v :: vs) + (energy X (v :: vs) : Int) =
      (z + h v) + linear X (bump h v) vs +
        (energy X vs : Int) := by
  rw [energy_cons, ite_eq_left hv, Int.natCast_add,
    insert_price]
  change
    z + ((if X v then h v else 0) + linear X h vs) +
        ((mass (fun w => if X w then cost v w else 0) vs : Int) +
          (energy X vs : Int)) =
      (z + h v) +
        (linear X h vs +
          (mass (fun w => if X w then cost v w else 0) vs : Int)) +
        (energy X vs : Int)
  rw [ite_eq_left hv]
  ac_rfl

abbrev Entry := List Bool × Int

/-- Each branch constructs a membership word and its exact signed
charge. Dropping all future pair costs and retaining every
negative price is a lower bound for every completion. -/
def search (lim : Int) (h : Nat → Int)
    (z : Int) : List Nat → List Entry
  | [] =>
    if z ≤ lim then [([], z)] else []
  | v :: vs =>
    if z + floorSum h (v :: vs) > lim then []
    else
      (search lim h z vs).map (fun t => (false :: t.1, t.2)) ++
      (search lim (bump h v) (z + h v) vs).map
        (fun t => (true :: t.1, t.2))

theorem search_complete (X : Nat → Bool)
    (lim : Int) (xs : List Nat) (h : Nat → Int) (z : Int)
    (small : z + linear X h xs + (energy X xs : Int) ≤ lim) :
    (xs.map X, z + linear X h xs + (energy X xs : Int)) ∈
      search lim h z xs := by
  induction xs generalizing z h with
  | nil =>
    have le : z ≤ lim := by
      simpa [linear, energy, pairs, mass] using small
    simp [linear, energy, pairs, mass, search, le]
  | cons v vs ih =>
    have cut : ¬ z + floorSum h (v :: vs) > lim :=
      Int.not_lt_of_ge
        (Int.le_trans (completion_lower X h z (v :: vs)) small)

    rw [search, ite_eq_right cut, List.map_cons]

    cases hv : X v with
    | false =>
      have eq := total_false X h z v vs hv
      rw [eq] at small ⊢
      apply List.mem_append.mpr
      left
      apply List.mem_map.mpr
      exact ⟨_, ih (h := h) (z := z) small, rfl⟩
    | true =>
      have eq := total_true X h z v vs hv
      rw [eq] at small ⊢
      apply List.mem_append.mpr
      right
      apply List.mem_map.mpr
      exact ⟨_, ih (h := bump h v) (z := z + h v) small, rfl⟩

def pool (k : Nat) : List Entry :=
  search (budget k) (fun _ => -price k) (offset k) vertices

theorem in_pool {k : Nat} (X : Nat → Bool)
    (s : score k X ≤ budget k) :
    (vertices.map X, score k X) ∈ pool k :=
  search_complete X _ vertices _ _ s

/-- Certify that every completion of a branch has nonnegative
charge. A nonnegative lower bound certifies the entire branch
immediately. Otherwise, both possible choices are checked. -/
private def verifyNonnegative
    (h : Nat → Int) (z : Int) : List Nat → Bool
  | [] =>
    if 0 ≤ z then true else false
  | v :: vs =>
    if 0 ≤ z + floorSum h (v :: vs) then true
    else
      verifyNonnegative h z vs &&
        verifyNonnegative (bump h v) (z + h v) vs

/-- Soundness of the Boolean branch-and-bound verifier. -/
private theorem verify_sound (X : Nat → Bool)
    (h : Nat → Int) (z : Int) (xs : List Nat)
    (checked : verifyNonnegative h z xs = true) :
    0 ≤ z + linear X h xs + (energy X xs : Int) := by
  induction xs generalizing h z with
  | nil =>
    by_cases hz : 0 ≤ z
    · simpa [linear, energy, pairs, mass] using hz
    · simp [verifyNonnegative, hz] at checked
  | cons v vs ih =>
    by_cases cut : 0 ≤ z + floorSum h (v :: vs)
    · exact Int.le_trans cut
        (completion_lower X h z (v :: vs))
    · have branches :
          verifyNonnegative h z vs = true ∧
          verifyNonnegative (bump h v) (z + h v) vs = true := by
        simpa only [verifyNonnegative, ite_eq_right cut,
          Bool.and_eq_true] using checked

      cases hv : X v with
      | false =>
        rw [total_false X h z v vs hv]
        exact ih (h := h) (z := z) branches.1
      | true =>
        rw [total_true X h z v vs hv]
        exact ih (h := bump h v) (z := z + h v) branches.2

section

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem charges_checked_four :
    verifyNonnegative (fun _ => -price 4)
      (offset 4) vertices = true := rfl

private theorem charges_checked_six :
    verifyNonnegative (fun _ => -price 6)
      (offset 6) vertices = true := rfl

private theorem charges_checked_eight :
    verifyNonnegative (fun _ => -price 8)
      (offset 8) vertices = true := rfl

end

theorem nonnegative (k : Nat)
    (idx : k = 4 ∨ k = 6 ∨ k = 8) (X : Nat → Bool) :
    0 ≤ score k X := by
  have checked :
      verifyNonnegative (fun _ => -price k)
        (offset k) vertices = true := by
    rcases idx with rfl | rfl | rfl
    · exact charges_checked_four
    · exact charges_checked_six
    · exact charges_checked_eight

  change 0 ≤ offset k + linear X (fun _ => -price k) vertices +
    (energy X vertices : Int)

  exact verify_sound X (fun _ => -price k)
    (offset k) vertices checked

private theorem constant_linear (X : Nat → Bool)
    (a : Int) (vs : List Nat) :
    linear X (fun _ => a) vs =
      a * ((vs.filter X).length : Int) := by
  induction vs with
  | nil =>
    simp [linear]
  | cons v vs ih =>
    cases h : X v <;>
      simp [linear, h, Int.mul_add] at ih ⊢ <;>
      grind

theorem score_eq (k : Nat) (X : Nat → Bool) :
    score k X =
      offset k - price k * ((vertices.filter X).length : Int) +
        (mass (ColumnCharges.internal X) corePairs : Int) := by
  change
    offset k + linear X (fun _ => -price k) vertices +
      (mass
        (fun e : Edge =>
          if X e.1 && X e.2 then cost e.1 e.2 else 0)
        (pairs vertices) : Int) =
      offset k - price k * ((vertices.filter X).length : Int) +
        (mass (ColumnCharges.internal X) corePairs : Int)

  rw [edges, constant_linear]

  have eq :
      (fun e : Edge =>
        if X e.1 && X e.2 then cost e.1 e.2 else 0) =
        ColumnCharges.internal X := by
    funext e
    rfl

  rw [eq]
  simp [Int.sub_eq_add_neg, Int.neg_mul]

end GraphicKL.CoreBlockSearch
