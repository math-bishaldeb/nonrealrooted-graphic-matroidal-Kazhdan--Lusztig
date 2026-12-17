import GraphicKL.CompleteQuotients

namespace GraphicKL.LowRankCount
open PartitionSums CompleteQuotients

/-- Restricted-growth continuations with at most d repeated labels. For a
    repeated label there are k choices. Introducing a new label has one. -/
def continuations : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | rem+1,k,0 => continuations rem (k+1) 0
  | rem+1,k,d+1 => k * continuations rem k d + continuations rem (k+1) (d+1)

private theorem impossible (k rem t : Nat) (h : k+rem < t) :
    collect (fun b => if t ≤ b then 1 else 0) rem k = 0 := by
  induction rem generalizing k with
  | zero => simp [collect, show ¬ t ≤ k by omega]
  | succ rem ih =>
    rw [collect,ih k (by omega),ih (k+1) (by omega)]
    simp

private theorem threshold (k rem d : Nat) :
    collect (fun b => if k+rem ≤ b+d then 1 else 0) rem k = continuations rem k d := by
  induction rem generalizing k d with
  | zero => simp [collect,continuations]
  | succ rem ih =>
    rw [collect]
    cases d with
    | zero =>
      have z := impossible k rem (k+(rem+1)) (by omega)
      have eq : (k+(rem+1)) = (k+1)+rem := by omega
      simp only [Nat.add_zero,z,Nat.mul_zero,Nat.zero_add,continuations]
      simpa [eq] using ih (k+1) 0
    | succ d =>
      have eq₁ : (fun b : Nat => if k+(rem+1) ≤ b+(d+1) then 1 else 0) =
          (fun b => if k+rem ≤ b+d then 1 else 0) := by
        funext b; by_cases h : k+rem ≤ b+d <;> simp [h,show (k+(rem+1) ≤ b+(d+1)) ↔ k+rem ≤ b+d by omega]
      have eq₂ : k+(rem+1) = (k+1)+rem := by omega
      calc
        _ = k * continuations rem k d +
            collect (fun b => if k+(rem+1) ≤ b+(d+1) then 1 else 0) rem (k+1) := by
              rw [← ih k d, ← eq₁]
        _ = _ := by rw [eq₂, ih,continuations]

private theorem unique_all_new (rem k : Nat) : continuations rem k 0 = 1 := by
  induction rem generalizing k with
  | zero => rfl
  | succ r ih => exact ih (k+1)

theorem continuation_bound (n d rem k : Nat) (cap : k+rem ≤ n) :
    continuations rem k d ≤ (1+n*n)^d := by
  induction d generalizing rem k with
  | zero => simp [unique_all_new]
  | succ d ih =>
    let B := (1+n*n)^d
    have one : 1 ≤ B := by
      change 0 < (1+n*n)^d
      exact Nat.pow_pos (by omega)
    have aux (s a : Nat) (size : a+s ≤ n) :
        continuations s a (d+1) ≤ 1+s*(n*B) := by
      induction s generalizing a with
      | zero => simp [continuations]
      | succ s step =>
        have old := Nat.mul_le_mul (show a ≤ n by omega) (ih s a (by omega))
        have new := step (a+1) (by omega)
        have combined := Nat.add_le_add old new
        change a*continuations s a d + continuations s (a+1) (d+1) ≤ _
        simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,B] using combined
    apply Nat.le_trans (aux rem k cap)
    have slots := Nat.mul_le_mul_right (n*B) (show rem ≤ n by omega)
    calc
      1+rem*(n*B) ≤ B + n*(n*B) := Nat.add_le_add one slots
      _ = _ := by simp [B, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm]

private theorem filter_weight {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = mass (fun x => if p x then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases eq : p x <;> simp [eq,mass] at ih ⊢ <;> omega

theorem partitions_low_rank (n d : Nat) :
    ((partitions n).filter (fun p => decide (n ≤ blockCount p+d))).length ≤ (1+n*n)^d := by
  rw [filter_weight]
  have h := sum_by_blocks (fun b => if n ≤ b+d then 1 else 0) n
  simp only [decide_eq_true_eq]
  rw [h]
  have eq := threshold 0 n d
  simp only [Nat.zero_add] at eq
  rw [eq]
  exact continuation_bound n d n 0 (by omega)

/-- A small-rank flat is counted among all small-rank vertex partitions
    even before enforcing connectivity. -/
theorem low_sum (g : Graph) (fuel i C : Nat)
    (h : ∀ p ∈ FlatSupport.flats g, g.order - blockCount p ≤ i →
      coeffFuel fuel (quotient g p) (i - (g.order - blockCount p)) ≤ C) :
    properZ fuel g i ≤ (1 + g.order * g.order)^i * C := by
  let rankOK := fun p : List Nat => decide (g.order ≤ blockCount p + i)
  let f := FlatSupport.term fuel g i
  have weighted (xs : List (List Nat))
      (subset : ∀ p ∈ xs, p ∈ FlatSupport.flats g) :
      mass f xs ≤ (xs.filter rankOK).length * C := by
    induction xs with
    | nil => simp [mass]
    | cons p xs ih =>
      have tail := ih (fun q hq => subset q (by simp [hq]))
      change f p + mass f xs ≤ ((p :: xs).filter rankOK).length * C
      by_cases le : g.order - blockCount p ≤ i
      · have yes : rankOK p = true := by simp [rankOK] <;> omega
        have head : f p ≤ C := by
          simpa only [f, FlatSupport.term, ite_eq_left le] using
            h p (subset p (by simp)) le
        simpa only [List.filter_cons, yes, ite_eq_left rfl, ite_true,
          List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using
          Nat.add_le_add head tail
      · have no : rankOK p = false := by simp [rankOK] <;> omega
        have head : f p = 0 := by
          simp only [f, FlatSupport.term, ite_eq_right le]
        simpa only [List.filter_cons, no, Bool.false_eq_true, ite_false,
          head, Nat.zero_add] using tail
  have sub (xs : List (List Nat)) (test : List Nat → Bool) :
      ((xs.filter test).filter rankOK).length ≤ (xs.filter rankOK).length := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      cases ht : test p <;> cases hr : rankOK p <;>
        simp only [List.filter_cons, ht, hr, ite_true, Bool.false_eq_true, ite_false,
          List.length_cons] <;> omega
  have filtered : ((FlatSupport.flats g).filter rankOK).length ≤
      ((partitions g.order).filter rankOK).length := by
    unfold FlatSupport.flats
    exact sub (partitions g.order) _
  have count := Nat.le_trans filtered (partitions_low_rank g.order i)
  exact Nat.le_trans (weighted (FlatSupport.flats g) (fun _ hp => hp))
    (Nat.mul_le_mul_right C count)

end GraphicKL.LowRankCount
