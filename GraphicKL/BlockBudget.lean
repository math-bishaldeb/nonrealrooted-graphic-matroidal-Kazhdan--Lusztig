import GraphicKL.FiniteCounts

namespace GraphicKL.BlockBudget

/-- A compact certificate for column occupancies. For two columns containing
    x and y cells of one block, at most min x y pairs share a row. -/
def pairCost (x y : Nat) : Nat := 9*x*y - 8*min x y

def pairs (f : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (xs.map (f x)).sum + pairs f xs

def freq (xs : List Nat) (k : Nat) : Nat := (xs.filter (· == k)).length
private def linear (x a b c d : Nat) :=
  a*pairCost x 1 + b*pairCost x 2 + c*pairCost x 3 + d*pairCost x 4

private def doubleCost (a b c d : Nat) : Int :=
  let n := fun (v : Nat) => (v : Int)
  2 * (n a*n b*10 + n a*n c*19 + n a*n d*28 +
       n b*n c*38 + n b*n d*56 + n c*n d*84) +
  (n a*(n a-1) + 20*n b*(n b-1) + 57*n c*(n c-1) + 112*n d*(n d-1))

def eligibleHeight (a b c d : Nat) : Nat :=
  if a+b+c+d < 2 then 0 else
  if 0 < d then 4 else if 0 < c then 3 else if 0 < b then 2 else 1

private theorem histogram (xs : List Nat) (small : ∀ x ∈ xs, x ≤ 4) :
    (∀ y, (xs.map (pairCost y)).sum =
      linear y (freq xs 1) (freq xs 2) (freq xs 3) (freq xs 4)) ∧
    xs.sum = freq xs 1 + 2*freq xs 2 + 3*freq xs 3 + 4*freq xs 4 ∧
    2*(pairs pairCost xs : Int) =
      doubleCost (freq xs 1) (freq xs 2) (freq xs 3) (freq xs 4) := by
  induction xs with
  | nil => simp [freq,linear,pairs,doubleCost]
  | cons x xs ih =>
    obtain ⟨row,total,quadratic⟩ := ih (fun z hz => small z (by simp [hz]))
    have h := small x (by simp)
    have cases' : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl <;>
      simp only [pairs,List.map_cons,List.sum_cons,row] <;>
      simp [freq,linear,pairCost,doubleCost] at total quadratic ⊢ <;> grind

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem charges : ∀ A B C D : Fin 9,
    let a := A.val
    let b := B.val
    let c := C.val
    let d := D.val
    let h := a+2*b+3*c+4*d
    let u := eligibleHeight a b c d
    a+b+c+d ≤ 8 →
      ((12*h+6*u : Nat) : Int) ≤ doubleCost a b c d + 48 ∧
      ((11*h+8*u : Nat) : Int) ≤ doubleCost a b c d + 44 := by decide

/-- A block that meets only one column receives zero charge in the marked
    column. Every other block can use its largest column occupancy. -/
def anchorCap (xs : List Nat) :=
  eligibleHeight (freq xs 1) (freq xs 2) (freq xs 3) (freq xs 4)

theorem per_block (xs : List Nat) (len : xs.length = 8) (small : ∀ x ∈ xs, x ≤ 4) :
    6*xs.sum + 3*anchorCap xs ≤ pairs pairCost xs + 24 ∧
    11*xs.sum + 8*anchorCap xs ≤ 2*pairs pairCost xs + 44 := by
  have bound (i : Nat) : freq xs i < 9 := by
    have f := List.length_filter_le (fun x => x == i) xs
    change (xs.filter _).length < 9
    omega
  have number (ys : List Nat) :
      freq ys 1 + freq ys 2 + freq ys 3 + freq ys 4 ≤ ys.length := by
    induction ys with
    | nil => decide
    | cons y ys ih =>
      by_cases a : y=1 <;> by_cases b : y=2 <;> by_cases c : y=3 <;> by_cases d : y=4 <;>
        simp [freq,a,b,c,d] at ih ⊢ <;> omega
  have count : freq xs 1 + freq xs 2 + freq xs 3 + freq xs 4 ≤ 8 := by
    simpa only [len] using number xs
  have h := charges
    ⟨freq xs 1, bound 1⟩ ⟨freq xs 2, bound 2⟩
    ⟨freq xs 3, bound 3⟩ ⟨freq xs 4, bound 4⟩ count
  obtain ⟨_, sz, eq⟩ := histogram xs small
  dsimp only at h
  unfold anchorCap
  omega

/-- Access the symmetric lower bound without exposing the histogram. -/
def blockCost (xs : List Nat) := pairs pairCost xs

structure Piece where
  cells : Nat
  marked : Nat
  loss : Nat

def Charges (q : Piece) : Prop :=
  6*q.cells+3*q.marked ≤ q.loss+24 ∧
  11*q.cells+8*q.marked ≤ 2*q.loss+44

theorem charges_of_columns (xs : List Nat) (len : xs.length=8)
    (small : ∀ x ∈ xs, x ≤ 4) (u loss : Nat) (hu : u ≤ anchorCap xs)
    (hl : blockCost xs ≤ loss) : Charges ⟨xs.sum,u,loss⟩ := by
  have h := per_block xs len small
  unfold blockCost at hl
  change 6*xs.sum+3*u ≤ loss+24 ∧ 11*xs.sum+8*u ≤ 2*loss+44
  omega

theorem sum_charges (qs : List Piece) (ok : ∀ q ∈ qs, Charges q) :
    6*(qs.map Piece.cells).sum + 3*(qs.map Piece.marked).sum ≤
        (qs.map Piece.loss).sum + 24*qs.length ∧
    11*(qs.map Piece.cells).sum + 8*(qs.map Piece.marked).sum ≤
        2*(qs.map Piece.loss).sum + 44*qs.length := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    have a := ok q (by simp)
    obtain ⟨b,c⟩ := ih (fun w hw => ok w (by simp [hw]))
    unfold Charges at a
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem thresholds (qs : List Piece) (ok : ∀ q ∈ qs, Charges q)
    (cells : (qs.map Piece.cells).sum = 32) (marked : 4 ≤ (qs.map Piece.marked).sum) :
    (qs.length ≤ 5 → 84 ≤ (qs.map Piece.loss).sum) ∧
    (qs.length ≤ 6 → 60 ≤ (qs.map Piece.loss).sum) := by
  have h := sum_charges qs ok
  omega

end GraphicKL.BlockBudget
