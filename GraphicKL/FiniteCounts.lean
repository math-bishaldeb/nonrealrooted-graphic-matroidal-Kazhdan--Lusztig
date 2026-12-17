import GraphicKL.Certificate

namespace GraphicKL

def chooseTwo (n : Nat) : Nat := n*(n-1)/2

/-- Minimum number of within-block pairs in a balanced allocation. -/
def balancedPairs (n b : Nat) : Nat :=
  let s := n / b
  let j := n % b
  (b-j)*chooseTwo s + j*chooseTwo (s+1)

def blockBound (k c : Nat) : Nat :=
  balancedPairs (32 - 4*c) (k-c) + (if k = 6 ∧ 3 ≤ c then 4 else 0)

private def candidates (k : Nat) := (List.range k).map (blockBound k)

theorem balance_tables :
    candidates 2 = [240,378] ∧
    candidates 4 = [112,117,132,190] ∧
    candidates 5 = [87,84,84,90,120] ∧
    candidates 6 = [70,65,60,61,60,70] := by decide

def stirling : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, k+1 => (k+1) * stirling n (k+1) + stirling n k

/-- Specialization of the mirrored Z recurrence to clique contractions:
    the number of partitions with k blocks is a Stirling number. -/
def cliqueFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f+1, n, i =>
    if n ≤ 1 then (if i = 0 then 1 else 0)
    else if 2*i ≥ n-1 then 0
    else
      let b := fun (j : Nat) =>
        ((List.range (n-1)).map fun t =>
          let k := t+1
          if n-k ≤ j then stirling n k * cliqueFuel f k (j-(n-k)) else 0).sum
      b (n-1-i) - b i

def cliqueCoeff (n i : Nat) : Nat := cliqueFuel (n+1) n i

set_option maxHeartbeats 0 in
theorem clique_entries :
    cliqueCoeff 4 1 = 1 ∧ cliqueCoeff 6 2 = 15 ∧ cliqueCoeff 8 3 = 735 := by decide

end GraphicKL
