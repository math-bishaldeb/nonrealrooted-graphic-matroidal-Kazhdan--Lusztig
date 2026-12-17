import GraphicKL.Encoding
import GraphicKL.BlockBudget

namespace GraphicKL.ColumnCharges
open PartitionSums BlockBudget PageExtensions FiveSums

private abbrev Mask := Bool × Bool × Bool × Bool
private def atRow (m : Mask) : Nat → Bool
  | 0 => m.1 | 1 => m.2.1 | 2 => m.2.2.1 | 3 => m.2.2.2 | _ => false
private def mask (X : Nat → Bool) (j : Nat) : Mask :=
  (X j,X (8+j),X (16+j),X (24+j))
private def pop (m : Mask) := m.1.toNat + m.2.1.toNat + m.2.2.1.toNat + m.2.2.2.toNat
private def col : List Nat := List.range 8
private def sizes (X : Nat → Bool) := col.map fun j => pop (mask X j)
private def rows : List (Nat × Nat) :=
  (List.range 4).flatMap fun r => (List.range 4).map fun s => (r,s)
private def tag (a b : Nat) : Edge := (min a b,max a b)
private def edge (i j : Nat) (r : Nat × Nat) :=
  tag (8*r.1+i) (8*r.2+j)
private def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | i::is => is.map (fun j => (i,j)) ++ pairsOf is
private def pairsOfCols := pairsOf col
private def crossEdges := pairsOfCols.flatMap fun p => rows.map (edge p.1 p.2)

private def maskWeight (m n : Mask) (r : Nat × Nat) :=
  if atRow m r.1 && atRow n r.2 then (if r.1=r.2 then 1 else 9) else 0

section

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem local_lower (m n : Mask) : pairCost (pop m) (pop n) ≤ mass (maskWeight m n) rows := by
  obtain ⟨a,b,c,d⟩ := m
  obtain ⟨u,v,w,x⟩ := n
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases u <;> cases v <;> cases w <;> cases x <;>
    exact Nat.lt_succ_iff.mp (Nat.blt_eq.mp rfl)

private theorem pop_small (m : Mask) : pop m ≤ 4 := by
  obtain ⟨a, b, c, d⟩ := m
  have bit (b : Bool) : b.toNat ≤ 1 := by
    cases b <;> simp [Bool.toNat]
  change a.toNat + b.toNat + c.toNat + d.toNat ≤ 4
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bit a) (bit b)) (bit c)) (bit d)

private def distinctEdges : List Edge → Bool
  | [] => true
  | e :: es => !es.contains e && distinctEdges es

private theorem nodup_of_distinctEdges (es : List Edge) (h : distinctEdges es = true) :
    es.Nodup := by
  induction es with
  | nil => exact List.nodup_nil
  | cons e es ih =>
    have both : e ∉ es ∧ distinctEdges es = true := by
      simpa [distinctEdges] using h
    exact List.nodup_cons.mpr ⟨both.1, ih both.2⟩

-- Each bucket contains only edges with the same first endpoint.
private def distinctByFirst : Nat → List Edge → Bool
  | 0, es => es.isEmpty
  | n + 1, es =>
    distinctEdges (es.filter fun e => e.1 == n) &&
      distinctByFirst n (es.filter fun e => !(e.1 == n))

private theorem nodup_of_distinctByFirst (n : Nat) (es : List Edge)
    (h : distinctByFirst n es = true) : es.Nodup := by
  induction n generalizing es with
  | zero =>
    cases es with
    | nil => exact List.nodup_nil
    | cons e es => simp [distinctByFirst] at h
  | succ n ih =>
    let inBucket : Edge → Bool := fun e => e.1 == n
    have checked : distinctEdges (es.filter inBucket) = true ∧
        distinctByFirst n (es.filter fun e => !inBucket e) = true := by
      simpa only [distinctByFirst, Bool.and_eq_true] using h
    apply (List.filter_append_perm inBucket es).nodup_iff.mp
    refine List.nodup_append.mpr ⟨nodup_of_distinctEdges _ checked.1, ih _ checked.2, ?_⟩
    intro a ha b hb eq
    subst b
    have yes := (List.mem_filter.mp ha).2
    have no := (List.mem_filter.mp hb).2
    simp [yes] at no

private theorem crossEdges_nodup : crossEdges.Nodup :=
  nodup_of_distinctByFirst 32 crossEdges rfl

private theorem crossEdges_mem_corePairs (e : Edge) (he : e ∈ crossEdges) : e ∈ corePairs := by
  have checked : crossEdges.all (fun e => Nat.blt e.1 e.2 && Nat.blt e.2 32) = true := rfl
  have bounds : e.1 < e.2 ∧ e.2 < 32 := by
    simpa only [Bool.and_eq_true, Nat.blt_eq] using List.all_eq_true.mp checked e he
  rcases e with ⟨u, v⟩
  apply List.mem_flatMap.mpr
  refine ⟨u, List.mem_range.mpr (Nat.lt_trans bounds.1 bounds.2), ?_⟩
  exact List.mem_map.mpr ⟨v, List.mem_filter.mpr
    ⟨List.mem_range.mpr bounds.2, decide_eq_true bounds.1⟩, rfl⟩

private theorem coordinates :
    pairsOfCols.all (fun p => rows.all fun r =>
      Nat.blt p.1 p.2 && (Nat.blt p.2 8 && (Nat.blt r.1 4 && (Nat.blt r.2 4 &&
        (pageCount (edge p.1 p.2 r) == 32 * (if r.1 = r.2 then 1 else 9)))))) = true :=
  rfl

end

def internal (X : Nat → Bool) (e : Edge) : Nat :=
  if X e.1 && X e.2 then pageCount e / 32 else 0

private theorem row_read (X : Nat → Bool) (c r : Nat) (hr : r < 4) :
    atRow (mask X c) r = X (8*r+c) := by
  have cases' : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by grind
  rcases cases' with rfl|rfl|rfl|rfl <;> simp [atRow,mask]

private theorem pair_mass {α : Type} (xs : List α) (f : α → Nat) :
    mass (fun p : α × α => pairCost (f p.1) (f p.2)) (pairsOf xs) =
      blockCost (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change mass _ (xs.map (fun j => (x,j)) ++ pairsOf xs) =
      ((xs.map f).map (pairCost (f x))).sum + blockCost (xs.map f)
    rw [append_mass,ih]
    simp [mass,List.map_map,Function.comp_def]

theorem monotone {α : Type} {xs : List α} {f g : α → Nat}
    (le : ∀ x ∈ xs, f x ≤ g x) : mass f xs ≤ mass g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (le _ (by simp)) (ih (fun y hy => le _ (by simp [hy])))

private theorem grid_lower (X : Nat → Bool) :
    blockCost (sizes X) ≤ mass (internal X) corePairs := by
  have le := Lifting.mass_inj crossEdges corePairs id (internal X) crossEdges_nodup
    crossEdges_mem_corePairs (fun _ _ _ _ e => e)
  apply Nat.le_trans _ le
  change blockCost (sizes X) ≤ mass (internal X) crossEdges
  rw [sizes, ← pair_mass]
  change _ ≤ mass (internal X) (pairsOfCols.flatMap fun p => rows.map (edge p.1 p.2))
  rw [flat_mass]
  apply monotone
  intro p hp
  have tags := List.all_eq_true.mp coordinates p hp
  apply Nat.le_trans (local_lower (mask X p.1) (mask X p.2))
  have eq : mass (maskWeight (mask X p.1) (mask X p.2)) rows =
      mass (internal X) (rows.map (edge p.1 p.2)) := by
    change _ = ((rows.map (edge p.1 p.2)).map (internal X)).sum
    rw [List.map_map]
    change mass _ rows = mass (fun r => internal X (edge p.1 p.2 r)) rows
    apply mass_congr
    intro r hr
    have data := List.all_eq_true.mp tags r hr
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq_true_eq] at data
    obtain ⟨_, _, ar, br, amount⟩ := data
    change maskWeight _ _ r = internal X (edge p.1 p.2 r)
    rw [internal,amount,maskWeight,row_read X _ _ ar,row_read X _ _ br]
    by_cases u : 8 * r.1 + p.1 ≤ 8 * r.2 + p.2
    · simp only [edge, tag, Nat.min_eq_left u, Nat.max_eq_right u]
      by_cases same : r.1 = r.2 <;> simp [same]
    · have v : 8 * r.2 + p.2 ≤ 8 * r.1 + p.1 :=
        Nat.le_of_lt (Nat.lt_of_not_ge u)
      simp only [edge, tag, Nat.min_eq_right v, Nat.max_eq_left v]
      by_cases same : r.1 = r.2 <;> simp [Bool.and_comm, same]
  exact Nat.le_of_eq eq

theorem addMass {α : Type} (f g : α → Nat) (xs : List α) :
    mass (fun a => f a + g a) xs = mass f xs + mass g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x+g x)+mass _ xs = (f x+mass f xs)+(g x+mass g xs)
    rw [ih]
    ac_rfl

private theorem zeroMass {α : Type} (xs : List α) :
    mass (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 + mass (fun _ => 0) xs = 0
    rw [Nat.zero_add, ih]

theorem swapMass {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    mass (fun x => mass (f x) ys) xs = mass (fun y => mass (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    change 0 = mass (fun _ => 0) ys
    exact (zeroMass ys).symm
  | cons x xs ih =>
    change mass (f x) ys + mass (fun a => mass (f a) ys) xs =
      mass (fun y => f x y + mass (fun a => f a y) xs) ys
    rw [ih,addMass]

theorem scaleMass {α : Type} (k : Nat) (f : α → Nat) (xs : List α) :
    k*mass f xs = mass (fun x => k*f x) xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    change k*(f x+mass f xs) = k*f x+mass _ xs
    rw [Nat.mul_add,ih]

theorem oneHot {bs : List Nat} (nd : bs.Nodup) (v n : Nat) :
    mass (fun b => if v=b then n else 0) bs = if v ∈ bs then n else 0 := by
  induction bs with
  | nil => simp [mass]
  | cons b bs ih =>
    obtain ⟨nb,ns⟩ := List.nodup_cons.mp nd
    by_cases h : v=b <;> by_cases t : v ∈ bs <;> simp_all [mass]

def hasLabel (f : Nat → Nat) (b v : Nat) := f v == b

theorem losses (f : Nat → Nat) (bs : List Nat) (nd : bs.Nodup) :
    32 * mass (fun b => mass (internal (hasLabel f b)) corePairs) bs ≤
      mass (CoreCuts.uncut f) corePairs := by
  rw [swapMass,scaleMass]
  apply monotone
  intro e _
  by_cases ep : f e.1 = f e.2
  · have same : mass (fun x => internal (hasLabel f x) e) bs =
        mass (fun b => if f e.2=b then pageCount e/32 else 0) bs := by
      apply mass_congr; intro b _
      by_cases h : f e.2=b <;> simp [internal,hasLabel,ep,h]
    rw [same,oneHot nd]
    by_cases h : f e.2 ∈ bs
    · rw [ite_eq_left h, CoreCuts.uncut, ite_eq_left ep, Nat.mul_comm 32]
      exact Nat.div_mul_le_self (pageCount e) 32
    · simp only [ite_eq_right h, Nat.mul_zero, Nat.zero_le]
  · have z : mass (fun x => internal (hasLabel f x) e) bs =
        mass (fun _ => 0) bs := by
      apply mass_congr; intro b _
      by_cases a : f e.1=b <;> by_cases c : f e.2=b <;> simp_all [internal,hasLabel]
    simp only [z, zeroMass, Nat.mul_zero, Nat.zero_le]

private theorem col_total (f : Nat → Nat) (bs : List Nat) (nd : bs.Nodup)
    (valid : ∀ v < 32, f v ∈ bs) (j : Nat) (hj : j < 8) :
    mass (fun b => pop (mask (hasLabel f b) j)) bs = 4 := by
  have hot (v : Nat) (hv : v < 32) :
      mass (fun b => ((f v == b).toNat)) bs = 1 := by
    have eq : mass (fun b => ((f v == b).toNat)) bs =
        mass (fun b => if f v=b then 1 else 0) bs :=
      mass_congr (by intro b _; by_cases e : f v=b <;> simp [e])
    rw [eq, oneHot nd, ite_eq_left (valid v hv)]
  change mass (fun b =>
    (f j == b).toNat + (f (8 + j) == b).toNat +
      (f (16 + j) == b).toNat + (f (24 + j) == b).toNat) bs = 4
  have h0 : j < 32 := Nat.lt_trans hj (by simp)
  have h1 : 8 + j < 32 := by grind
  have h2 : 16 + j < 32 := by grind
  have h3 : 24 + j < 32 := by grind
  rw [addMass, addMass, addMass, hot j h0, hot _ h1, hot _ h2, hot _ h3] <;> rfl

private def positiveCols (X : Nat → Bool) := col.filter fun j => Nat.blt 0 (pop (mask X j))
private def firstCol (X : Nat → Bool) := (positiveCols X).head?.getD 8

private theorem count_above (X : Nat → Bool) :
    (positiveCols X).length ≤ freq (sizes X) 1 + freq (sizes X) 2 +
       freq (sizes X) 3 + freq (sizes X) 4 := by
  have aux (ls : List Nat) :
      (ls.filter fun j => Nat.blt 0 (pop (mask X j))).length ≤
      freq (ls.map (fun j => pop (mask X j))) 1 + freq (ls.map (fun j => pop (mask X j))) 2 +
      freq (ls.map (fun j => pop (mask X j))) 3 + freq (ls.map (fun j => pop (mask X j))) 4 := by
    induction ls with
    | nil => exact Nat.zero_le _
    | cons j ls ih =>
      have bound := pop_small (mask X j)
      have h : pop (mask X j)=0 ∨ pop (mask X j)=1 ∨ pop (mask X j)=2 ∨
          pop (mask X j)=3 ∨ pop (mask X j)=4 := by grind
      rcases h with h | h | h | h | h <;>
        simp [freq, h] at ih ⊢ <;> grind
  exact aux col

private theorem cap_at (X : Nat → Bool) {j : Nat} (hj : j < 8) (away : j ≠ firstCol X) :
    pop (mask X j) ≤ anchorCap (sizes X) := by
  let u := pop (mask X j)
  by_cases z : u=0
  · change u ≤ _
    rw [z]
    exact Nat.zero_le _
  have positive : 0 < u := Nat.pos_of_ne_zero z
  have mem : j ∈ positiveCols X := List.mem_filter.mpr ⟨List.mem_range.mpr hj, by
    simpa only [Nat.blt_eq] using positive⟩
  have two : 2 ≤ (positiveCols X).length := by
    cases eq : positiveCols X with
    | nil => simp [eq] at mem
    | cons c cs =>
      have diff : j ≠ c := by simpa [firstCol,eq] using away
      have tail : j ∈ cs := by simpa [eq,diff] using mem
      cases cs with
      | nil => simp at tail
      | cons => simp
  have pos : 0 < freq (sizes X) u := by
    have hit : u ∈ sizes X := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have mem' : u ∈ (sizes X).filter (· == u) := List.mem_filter.mpr ⟨hit, by simp⟩
    cases eq : (sizes X).filter (· == u) with
    | nil => simp [eq] at mem'
    | cons => simp [freq, eq]
  have bound : u ≤ 4 := pop_small _
  have many : ¬ (freq (sizes X) 1 + freq (sizes X) 2 +
      freq (sizes X) 3 + freq (sizes X) 4 < 2) :=
    Nat.not_lt_of_ge (Nat.le_trans two (count_above X))
  change u ≤ eligibleHeight (freq (sizes X) 1) (freq (sizes X) 2)
    (freq (sizes X) 3) (freq (sizes X) 4)
  rw [eligibleHeight, ite_eq_right many]
  have small : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by grind
  by_cases h4 : 0 < freq (sizes X) 4
  · simpa only [ite_eq_left h4] using bound
  rw [ite_eq_right h4]
  by_cases h3 : 0 < freq (sizes X) 3
  · rw [ite_eq_left h3]
    grind
  rw [ite_eq_right h3]
  by_cases h2 : 0 < freq (sizes X) 2
  · rw [ite_eq_left h2]
    grind
  rw [ite_eq_right h2]
  grind

theorem affine_core_bound (f : Nat → Nat) (bs : List Nat) (nd : bs.Nodup)
    (valid : ∀ v < 32, f v ∈ bs) (cap : bs.length ≤ 7) :
    32*204 + weightedCrossings f corePairs ≤ 100352 + 32*24*bs.length ∧
    32*384 + 2*weightedCrossings f corePairs ≤ 2*100352 + 32*44*bs.length := by
  let taken := bs.map fun b => firstCol (hasLabel f b)
  have anchor : ∃ j ∈ col, j ∉ taken := by
    by_cases existsFree : ∃ j ∈ col, j ∉ taken
    · exact existsFree
    · have sub : col ⊆ taken := by
        intro j hj
        by_cases member : j ∈ taken
        · exact member
        · exact False.elim (existsFree ⟨j, hj, member⟩)
      have le : 8 ≤ bs.length := by
        have ndCol : col.Nodup := List.nodup_range
        have h := ndCol.length_le_of_subset sub
        simpa [col, taken] using h
      exact False.elim ((by simp : ¬ (8 : Nat) ≤ 7) (Nat.le_trans le cap))
  obtain ⟨j,hj,free⟩ := anchor
  have j8 := List.mem_range.mp hj
  let piece := fun b => let X := hasLabel f b
    Piece.mk (sizes X).sum (pop (mask X j)) (mass (internal X) corePairs)
  have good : ∀ q ∈ bs.map piece, Charges q := by
    intro q hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    apply charges_of_columns (sizes (hasLabel f b)) (by simp [sizes,col])
    · intro v hv
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
      exact pop_small _
    · apply cap_at _ j8
      intro eq
      exact free (List.mem_map.mpr ⟨b,hb,eq.symm⟩)
    · exact grid_lower _
  have cells : ((bs.map piece).map Piece.cells).sum = 32 := by
    simp only [List.map_map,Function.comp_def,piece]
    change mass (fun b => mass (fun c => pop (mask (hasLabel f b) c)) col) bs = 32
    rw [swapMass]
    have h : mass (fun c => mass (fun b => pop (mask (hasLabel f b) c)) bs) col =
        mass (fun _ => 4) col := mass_congr (fun c hc => col_total f bs nd valid c (List.mem_range.mp hc))
    rw [h] <;> rfl
  have marked : 4 ≤ ((bs.map piece).map Piece.marked).sum := by
    simpa [piece,mass,List.map_map,Function.comp_def] using (Nat.le_of_eq (col_total f bs nd valid j j8).symm)
  have bounds := sum_charges _ good
  rw [cells] at bounds
  have link := losses f bs nd
  have sum := CoreCuts.complementary f corePairs
  rw [construction_numbers.2] at sum
  simp only [List.length_map,List.map_map,Function.comp_def,piece] at bounds
  change 32 * ((bs.map fun b => mass (internal (hasLabel f b)) corePairs).sum) ≤ _ at link
  simp only [List.map_map,Function.comp_def,piece] at marked
  obtain ⟨first, second⟩ := bounds
  constructor <;> grind

theorem core_bound (f : Nat → Nat) (bs : List Nat) (nd : bs.Nodup)
    (valid : ∀ v < 32, f v ∈ bs) (cap : bs.length ≤ 6) :
    (bs.length ≤ 5 → weightedCrossings f corePairs ≤ 32*(3136-84)) ∧
    weightedCrossings f corePairs ≤ 32*(3136-60) := by
  obtain ⟨first, second⟩ :=
    affine_core_bound f bs nd valid (Nat.le_trans cap (by simp))
  constructor
  · intro h
    grind
  · grind

end GraphicKL.ColumnCharges
