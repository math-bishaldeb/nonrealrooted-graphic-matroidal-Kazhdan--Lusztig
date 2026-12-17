import GraphicKL.Graph

namespace GraphicKL.TwoBlockCuts

/-- Column bit i specifies the side of the cut occupied by row i. -/
abbrev Mask := Fin 16

private def count (xs : List Nat) (test : Nat → Bool) : Int := ((xs.filter test).length : Int)
def deviation (a : Mask) : Int := count (List.range 4) (fun i => a.val.testBit i) - 2
def distance (a b : Mask) : Int :=
  count (List.range 4) (fun i => a.val.testBit i != b.val.testBit i)

/-- Actual crossing weight of the sixteen core edges joining two distinct
    columns. Edges on a common row have weight 1 and the others have weight 9. -/
def between (a b : Mask) : Int :=
  ((List.range 4).map fun i => ((List.range 4).map fun j =>
    if a.val.testBit i = b.val.testBit j then (0 : Int) else if i = j then 1 else 9).sum).sum

private def spread (a b : Mask) :=
  (deviation a - deviation b) * (deviation a - deviation b)

set_option maxHeartbeats 0 in
private theorem mask_facts : ∀ a b : Mask,
    between a b = 72 - 18 * deviation a * deviation b - 8 * distance a b ∧
    spread a b ≤ 4 * distance a b ∧ 0 ≤ distance a b ∧
    (distance a b = 0 ↔ a = b) := by decide

private def total (f : Mask → Int) : List Mask → Int
  | [] => 0
  | a::as => f a + total f as

private def pairs (f : Mask → Mask → Int) : List Mask → Int
  | [] => 0
  | a::as => total (f a) as + pairs f as

private def square (a : Mask) := deviation a * deviation a

private theorem single (a : Mask) (xs : List Mask) :
    total (spread a) xs = (xs.length : Int) * square a
        - 2 * deviation a * total deviation xs + total square xs ∧
    total (between a) xs = 72 * (xs.length : Int)
        - 18 * deviation a * total deviation xs - 8 * total (distance a) xs ∧
    total (spread a) xs ≤ 4 * total (distance a) xs ∧ 0 ≤ total (distance a) xs := by
  induction xs with
  | nil => simp [total]
  | cons b bs ih =>
    have h := mask_facts a b
    simp only [List.length_cons,Int.natCast_succ,total,square,spread] at *
    grind

private theorem moments (xs : List Mask) :
    pairs spread xs = (xs.length : Int) * total square xs
        - total deviation xs * total deviation xs ∧
    2 * pairs between xs = 72 * (xs.length : Int) * ((xs.length : Int)-1)
        - 18 * (total deviation xs * total deviation xs - total square xs)
        - 16 * pairs distance xs ∧
    pairs spread xs ≤ 4 * pairs distance xs ∧ 0 ≤ pairs distance xs := by
  induction xs with
  | nil => simp [total,pairs]
  | cons a as ih =>
    have h := single a as
    simp only [List.length_cons,Int.natCast_succ,total,pairs,square] at *
    grind

def cut (xs : List Mask) : Int := pairs between xs

private theorem self_nonnegative (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have m : 0 ≤ -z := by omega
    have hm := Int.mul_nonneg m m
    grind

/-- A bound for every coloring of the 32 core vertices. Variation of the
    column sizes is controlled by the sum of row disagreements. -/
theorem cut_bound (xs : List Mask) (h : xs.length = 8) :
    cut xs ≤ 2016 := by
  have m := moments xs
  rw [h] at m
  have sq := self_nonnegative (total deviation xs)
  unfold cut
  omega

private theorem zero_total (a : Mask) (xs : List Mask) (h : total (distance a) xs = 0) :
    ∀ b ∈ xs, b = a := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have d := (mask_facts a b).2.2.1
    have t := (single a bs).2.2.2
    change distance a b + total (distance a) bs = 0 at h
    have eq : a = b := (mask_facts a b).2.2.2.mp (by omega)
    intro c hc
    rcases List.mem_cons.mp hc with eq' | tail
    · exact eq'.trans eq.symm
    · exact ih (by omega) c tail

private theorem zero_sum_same (a : Mask) (xs : List Mask) (h : ∀ b ∈ xs, b = a) :
    total deviation xs = (xs.length : Int)*deviation a := by
  induction xs with
  | nil => simp [total]
  | cons b bs ih =>
    have first := h b (by simp)
    have rest := ih (fun x hx => h x (by simp [hx]))
    simp [total,first,rest] <;> grind

/-- Only constant sequences of balanced column masks attain the maximum.
    There are six oriented choices of such a mask. -/
theorem maximal_cut (a : Mask) (as : List Mask) (n : (a::as).length = 8)
    (h : cut (a::as) = 2016) : deviation a = 0 ∧ ∀ b ∈ as, b = a := by
  let xs := a::as
  have m := moments xs
  have len : xs.length = 8 := n
  rw [len] at m
  change pairs between xs = 2016 at h
  have sq := self_nonnegative (total deviation xs)
  have dz : pairs distance xs = 0 := by omega
  have sz : total deviation xs * total deviation xs = 0 := by omega
  have z : total deviation xs = 0 := by
    rcases Int.mul_eq_zero.mp sz with H | H <;> exact H
  change total (distance a) as + pairs distance as = 0 at dz
  have d₁ := (single a as).2.2.2
  have d₂ := (moments as).2.2.2
  have same := zero_total a as (by omega)
  have u := zero_sum_same a xs (by
    intro b hb
    rcases List.mem_cons.mp hb with eq | tail
    · exact eq
    · exact same b tail)
  rw [len,z] at u
  exact ⟨by omega,same⟩

theorem balanced_masks :
    ((List.finRange 16).filter (fun a => decide (deviation a = 0))).length = 6 := by decide

end GraphicKL.TwoBlockCuts
