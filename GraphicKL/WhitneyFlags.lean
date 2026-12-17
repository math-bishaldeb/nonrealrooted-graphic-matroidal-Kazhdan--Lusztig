import GraphicKL.LatticeCharacteristic

namespace GraphicKL.WhitneyFlags
open LatticePolynomial
noncomputable section
open Classical

private abbrev total {α : Type} (xs : List α) (w : α → Int) := (xs.map w).sum

/-- Proudfoot–Xu–Young, Corollary 2.5, stated on the interval above x.
The first sum includes x and the second runs over strict successors.
reverseP sets a coefficient with a negative formal index equal to zero. -/
theorem pxy_corollary_2_5 {α : Type} (L : Ranked α)
    (bound : ∀ y ∈ L.entries, L.rank y ≤ L.topRank) (x : α) (i : Nat) :
    coeff L x i =
      LatticeCharacteristic.total L (fun y => LatticeCharacteristic.reverseP L y i) x
        - proper L (coeff L) x i := by
  rw [LatticeCharacteristic.total_reverse L bound x i]
  rw [zCoeff]
  grind

/-- In the lower half the upper complementary coefficient vanishes.
This is the two-proper-sums form used for the flag expansion below. -/
private theorem mirrored_low {α : Type} (L : Ranked α)
    (bound : ∀ y ∈ L.entries, L.rank y ≤ L.topRank) (x : α) (i : Nat)
    (low : 2*i < corank L x) :
    coeff L x i = proper L (coeff L) x (corank L x-i) - proper L (coeff L) x i := by
  have rev := LatticeCharacteristic.total_reverse L bound x i
  have pal := symmetry L x i (by grind) bound
  have zero := high_degree L x (corank L x-i) (by grind) (by grind)
  calc
    coeff L x i = _ := pxy_corollary_2_5 L bound x i
    _ = zCoeff L x (corank L x-i) - proper L (coeff L) x i := by rw [rev,pal]
    _ = _ := by simp only [zCoeff,zero,Int.zero_add]

/-- A linear expression in flag Whitney numbers. A letter is the absolute
corank of the next flat, measured against the top of the original lattice. -/
inductive Formula where
  | zero
  | unit
  | add (a b : Formula)
  | sub (a b : Formula)
  | «prefix» (k : Nat) (a : Formula)

def Formula.eval : Formula → (List Nat → Int) → Int
  | .zero, _ => 0
  | .unit, w => w []
  | .add a b, w => a.eval w + b.eval w
  | .sub a b, w => a.eval w - b.eval w
  | .prefix k a, w => a.eval (fun word => w (k :: word))

/-- Expand the expression into signed corank words, in the order in which
its sums are traversed. true denotes a positive summand. -/
def Formula.words : Formula → Bool → List Nat → List (Bool × List Nat)
  | .zero, _, _ => []
  | .unit, positive, pre => [(positive,pre)]
  | .add a b, positive, pre => a.words positive pre ++ b.words positive pre
  | .sub a b, positive, pre => a.words positive pre ++ b.words (!positive) pre
  | .prefix k a, positive, pre => a.words positive (pre ++ [k])

def weighted (w : List Nat → Int) (t : Bool × List Nat) : Int :=
  if t.1 then w t.2 else -(w t.2)

theorem Formula.words_correct (p : Formula) (w : List Nat → Int)
    (positive : Bool) (pre : List Nat) :
    ((p.words positive pre).map (weighted w)).sum =
      if positive then p.eval (fun s => w (pre++s))
      else -(p.eval (fun s => w (pre++s))) := by
  induction p generalizing pre positive with
  | zero => cases positive <;> simp [Formula.words, Formula.eval]
  | unit => cases positive <;> simp [Formula.words, Formula.eval, weighted]
  | add a b ha hb =>
    simp only [Formula.words,List.map_append,List.sum_append,ha,hb,Formula.eval]
    cases positive <;> simp <;> grind
  | sub a b ha hb =>
    simp only [Formula.words,List.map_append,List.sum_append,ha,hb,Formula.eval]
    cases positive <;> simp <;> grind
  | «prefix» k a ih =>
    rw [Formula.words,ih] <;>
      simp only [Formula.eval,List.append_assoc,List.cons_append,List.nil_append]

private theorem eval_total {α : Type} (p : Formula) (xs : List α)
    (w : α → List Nat → Int) :
    p.eval (fun s => total xs (fun x => w x s)) = total xs (fun x => p.eval (w x)) := by
  induction p generalizing w with
  | zero => exact (LatticeCharacteristic.emptySum xs).symm
  | unit => rfl
  | add a b ha hb =>
    simp only [Formula.eval, ha, hb]
    exact (LatticeCharacteristic.linear xs _ _).symm
  | sub a b ha hb =>
    simp only [Formula.eval, ha, hb]
    exact (LatticeCharacteristic.difference xs _ _).symm
  | «prefix» k a ih => exact ih (fun x s => w x (k::s))

def layer {α : Type} (L : Ranked α) (x : α) (k : Nat) :=
  (above L x).filter (fun y => corank L y == k)

private theorem layer_total {α : Type} (L : Ranked α) (x : α) (k : Nat) (f : α → Int) :
    total (layer L x k) f =
      total (above L x) (fun y => if corank L y = k then f y else 0) := by
  have filtered : total (layer L x k) f =
      total (above L x) (fun y => if corank L y == k then f y else 0) :=
    (LatticeCharacteristic.filter_sum (above L x) (fun y => corank L y == k) f).symm
  simpa only [beq_iff_eq] using filtered

/-- Number of strict chains above x with the indicated sequence of coranks.
The empty chain is counted once. All arithmetic in the final expression is signed. -/
def whitney {α : Type} (L : Ranked α) : List Nat → α → Int
  | [], _ => 1
  | k :: ks, x => total (layer L x k) (whitney L ks)

private theorem prefix_eval {α : Type} (L : Ranked α) (x : α) (k : Nat) (p : Formula) :
    (Formula.prefix k p).eval (fun s => whitney L s x) =
      total (layer L x k) (fun y => p.eval (fun s => whitney L s y)) :=
  eval_total p _ (fun y s => whitney L s y)

private def combine (xs : List Nat) (p : Nat → Formula) : Formula :=
  xs.foldr (fun j acc => .add (p j) acc) .zero

private theorem eval_combine (xs : List Nat) (p : Nat → Formula) (w : List Nat → Int) :
    (combine xs p).eval w = total xs (fun j => (p j).eval w) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (p a).eval w + (combine xs p).eval w = (p a).eval w + total xs _
    rw [ih]

/-- Group the two sides of the mirrored flat sum by the coefficient degree j
of the upper interval. Every recursive nonconstant term has j < i. -/
def expansion : Nat → Nat → Nat → Formula
  | 0, _, _ => .zero
  | n+1, r, i =>
    if i=0 then (if r=0 then .unit else .prefix 0 .unit)
    else if r≤2*i then .zero
    else .sub
      (combine (List.range i) fun j => .prefix (i+j) (expansion n (i+j) j))
      (combine (List.range i) fun j => .prefix (r-i+j) (expansion n (r-i+j) j))

private theorem shifted_delta (n b k : Nat) (f : Nat → Int) :
    total (List.range n) (fun j => if k=b+j then f j else 0) =
    if b≤k ∧ k<b+n then f (k-b) else 0 := by
  by_cases start : b ≤ k
  · have pred (j : Nat) : k = b+j ↔ k-b = j := by grind
    simp only [pred]
    have hit :
        total (List.range n)
          (fun j => if k-b = j then f j else 0) =
        if k-b ∈ List.range n then f (k-b) else 0 :=
      LatticeCharacteristic.deltaSum
        (List.range n) List.nodup_range (k-b) f
    rw [hit]
    simp only [List.mem_range, start, true_and]
    have inside : k-b < n ↔ k < b+n := by grind
    simp only [inside]
  · have never (j : Nat) : ¬ k = b+j := by grind
    simp only [never, ite_false, start, false_and]
    exact LatticeCharacteristic.emptySum _

private theorem layers_sum {α : Type} (L : Ranked α) (x : α) (n b : Nat)
    (f : α → Nat → Int) :
    total (List.range n) (fun j => total (layer L x (b+j)) (fun y => f y j)) =
    total (above L x) (fun y => if b≤corank L y ∧ corank L y<b+n
                                  then f y (corank L y-b) else 0) := by
  let term := fun j y => if corank L y = b+j then f y j else 0
  calc
    _ = total (List.range n) (fun j => total (above L x) (term j)) := by
      apply LatticeCharacteristic.sameSum
      intro j _
      exact layer_total L x (b+j) (fun y => f y j)
    _ = total (above L x) (fun y => total (List.range n) (fun j => term j y)) :=
      LatticeCharacteristic.swap (List.range n) (above L x) term
    _ = _ := by
      apply LatticeCharacteristic.sameSum
      intro y _
      exact shifted_delta n b (corank L y) (f y)

private theorem shift_adds {α : Type} {L : Ranked α} {x y : α}
    (bound : ∀ u ∈ L.entries, L.rank u ≤ L.topRank) (hy : y ∈ above L x) :
    0 < L.rank y-L.rank x ∧ corank L y+(L.rank y-L.rank x)=corank L x := by
  obtain ⟨mem,_,lt⟩ := (mem_above L x y).mp hy
  have cap := bound y mem
  simp only [corank]
  grind

private theorem constant_flag {α : Type} (L : Ranked α)
    (bound : ∀ u ∈ L.entries, L.rank u ≤ L.topRank) (x : α) (pos : 0<corank L x) :
    coeff L x 0 = total (layer L x 0) (fun _ => 1) := by
  rw [mirrored_low L bound x 0 pos, Nat.sub_zero]
  have lo : proper L (coeff L) x 0 = 0 := by
    calc
      _ = total (above L x) (fun _ => 0) := by
        apply LatticeCharacteristic.sameSum
        intro y hy
        have h := (shift_adds bound hy).1
        simp only [ite_eq_right (Nat.not_le.mpr h)]
      _ = 0 := LatticeCharacteristic.emptySum _
  rw [lo, Int.sub_zero]
  rw [layer_total]
  apply LatticeCharacteristic.sameSum
  intro y hy
  obtain ⟨_,e⟩ := shift_adds bound hy
  have le : L.rank y-L.rank x ≤ corank L x := by grind
  have idx : corank L x-(L.rank y-L.rank x) = corank L y := by grind
  by_cases z : corank L y=0
  · simp only [ite_eq_left le, idx, ite_eq_left z]
    rw [z, rank_zero L y z 0] <;> rfl
  · have vanish := high_degree L y (corank L y) (by grind) (by grind)
    simp only [ite_eq_left le, idx, vanish, ite_eq_right z]

/-- All-degree flag Whitney formula on a finite ranked flat lattice.
The hypothesis bounds ranks of enumerated flats. No sign condition occurs. -/
theorem expansion_correct {α : Type} (L : Ranked α)
    (bound : ∀ y ∈ L.entries, L.rank y ≤ L.topRank) (n : Nat) (x : α) (i : Nat)
    (enough : i<n) :
    (expansion n (corank L x) i).eval (fun s => whitney L s x) = coeff L x i := by
  induction n generalizing x i with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ n ih =>
    let r := corank L x
    change (expansion (n+1) r i).eval _ = _
    by_cases zi : i=0
    · subst i
      by_cases zr : r=0
      · simpa [expansion,zr,Formula.eval,whitney] using (rank_zero L x zr 0).symm
      · simpa [expansion,zr,prefix_eval,Formula.eval,whitney] using
          (constant_flag L bound x (Nat.pos_of_ne_zero zr)).symm
    by_cases high : r≤2*i
    · by_cases zr : r=0
      · simp [expansion,zi,high,Formula.eval,rank_zero L x zr]
      · simp [expansion,zi,high,Formula.eval,high_degree L x i (Nat.pos_of_ne_zero zr) high]
    have valid : 2*i<r := Nat.lt_of_not_ge high
    have grouped (b : Nat) :
        (combine (List.range i) (fun j => .prefix (b+j) (expansion n (b+j) j))).eval
            (fun s => whitney L s x) =
          total (above L x) (fun y => if b≤corank L y ∧ corank L y<b+i
            then coeff L y (corank L y-b) else 0) := by
      rw [eval_combine, ← layers_sum L x i b (coeff L)]
      apply LatticeCharacteristic.sameSum
      intro j hj
      rw [prefix_eval]
      apply LatticeCharacteristic.sameSum
      intro y hy
      have atRank : corank L y=b+j := by
        simpa only [beq_iff_eq] using (List.mem_filter.mp hy).2
      rw [← atRank]
      exact ih y j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) (Nat.le_of_lt_succ enough))
    rw [expansion,ite_eq_right zi,ite_eq_right high]
    change _ - _ = _
    rw [grouped i, grouped (r-i),mirrored_low L bound x i valid]
    congr 1
    · apply LatticeCharacteristic.sameSum
      intro y hy
      obtain ⟨_,add⟩ := shift_adds bound hy
      change corank L y + (L.rank y-L.rank x)=r at add
      change (if _ then _ else _) =
        (if L.rank y-L.rank x ≤ r-i then coeff L y (r-i-(L.rank y-L.rank x)) else 0)
      by_cases lo : i≤corank L y
      · have rangeOK : L.rank y-L.rank x ≤ r-i := by grind
        have idx : r-i-(L.rank y-L.rank x)=corank L y-i := by grind
        by_cases hi : corank L y<i+i
        · have inside : i ≤ corank L y ∧ corank L y < i+i := ⟨lo, hi⟩
          rw [ite_eq_left inside, ite_eq_left rangeOK, idx]
        · have vanish := high_degree L y (corank L y-i) (by grind) (by grind)
          have outside : ¬(i ≤ corank L y ∧ corank L y < i+i) := fun h => hi h.2
          rw [ite_eq_right outside, ite_eq_left rangeOK, idx, vanish]
      · have out : ¬ L.rank y-L.rank x ≤ r-i := by grind
        have outside : ¬(i ≤ corank L y ∧ corank L y < i+i) := fun h => lo h.1
        rw [ite_eq_right outside, ite_eq_right out]
    · apply LatticeCharacteristic.sameSum
      intro y hy
      obtain ⟨drop,add⟩ := shift_adds bound hy
      change corank L y+(L.rank y-L.rank x)=r at add
      have short : corank L y<r-i+i := by grind
      have cond : r-i≤corank L y ↔ L.rank y-L.rank x≤i := by grind
      have idx : corank L y-(r-i)=i-(L.rank y-L.rank x) := by grind
      simp only [short, and_true, cond, idx]

end
end GraphicKL.WhitneyFlags
