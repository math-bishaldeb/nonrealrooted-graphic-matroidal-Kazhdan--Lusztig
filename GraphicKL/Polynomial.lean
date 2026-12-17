import GraphicKL.Graph

namespace GraphicKL

/-- Restricted-growth strings. Labels appear in order of their first occurrence,
    so each unordered partition is counted once. -/
def partitions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (partitions n).flatMap fun p =>
      let blocks := p.foldl (fun b x => max b (x+1)) 0
      (List.range (blocks+1)).map fun c => p ++ [c]

def blockCount (p : List Nat) : Nat := p.foldl (fun b x => max b (x+1)) 0

def members (p : List Nat) (b : Nat) : List Nat :=
  (List.range p.length).filter fun v => p[v]? == some b

def connectedBlock (g : Graph) (vs : List Nat) : Bool :=
  match vs with
  | [] => false
  | root :: _ =>
    let expand := fun (seen : List Nat) =>
      vs.filter fun u => seen.contains u || seen.any (fun v => g.adj v u)
    let reached := (List.range vs.length).foldl (fun seen _ => expand seen) [root]
    vs.all fun u => reached.contains u

def quotient (g : Graph) (p : List Nat) : Graph where
  order := blockCount p
  adj a b := a != b && (members p a).any fun u =>
    (members p b).any fun v => g.adj u v

/-- KL coefficient by the palindromic Z recurrence for connected simple graphs.
    A proper partition contracts at least one edge, so order fuel suffices.
    For B = sum over non-discrete connected partitions of t^d P_quotient,
    P_i = B_(rank-i) - B_i below half-rank. Nonnegativity of ordinary graphic
    KL coefficients makes natural subtraction equivalent to integer subtraction. -/
def coeffFuel : Nat → Graph → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, g, i =>
    if g.order ≤ 1 then (if i = 0 then 1 else 0)
    else if 2*i ≥ g.order-1 then 0
    else
      let proper := (partitions g.order).filter fun p =>
        decide (blockCount p < g.order) &&
        (List.range (blockCount p)).all (fun b => connectedBlock g (members p b))
      let mirroredSum := fun (degree : Nat) =>
        (proper.map fun p =>
          let d := g.order - blockCount p
          if d ≤ degree then coeffFuel fuel (quotient g p) (degree-d) else 0).sum
      mirroredSum (g.order-1-i) - mirroredSum i

def klCoeff (g : Graph) : Nat → Nat := coeffFuel (g.order+1) g

def LogConcave (a : Nat → Nat) : Prop :=
  ∀ j, a j * a (j+2) ≤ a (j+1) * a (j+1)

end GraphicKL
