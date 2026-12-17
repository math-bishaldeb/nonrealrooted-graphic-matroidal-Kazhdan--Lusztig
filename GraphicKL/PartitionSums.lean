import GraphicKL.FlatSupport

namespace GraphicKL.PartitionSums

abbrev mass {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum

theorem append_mass {α : Type} (f : α → Nat) (xs ys : List α) :
    mass f (xs ++ ys) = mass f xs + mass f ys := by simp [mass]

theorem flat_mass {α β : Type} (f : β → Nat) (h : α → List β)
    (xs : List α) :
    mass f (xs.flatMap h) = mass (fun a => mass f (h a)) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change mass f (h a ++ as.flatMap h) =
      mass f (h a) + mass (fun x => mass f (h x)) as
    rw [append_mass, ih]

theorem mass_congr {α : Type} {xs : List α} {f h : α → Nat}
    (eq : ∀ x ∈ xs, f x = h x) : mass f xs = mass h xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + mass f xs = h x + mass h xs
    rw [eq x (by simp), ih (fun y hy => eq y (by simp [hy]))]

theorem mass_le {α : Type} {xs : List α} {f : α → Nat} {b : Nat}
    (bound : ∀ x ∈ xs, f x ≤ b) : mass f xs ≤ xs.length*b := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have h := Nat.add_le_add (bound x (by simp)) (ih (fun y hy => bound y (by simp [hy])))
    simpa [mass, Nat.succ_mul, Nat.add_comm] using h

def next (p : List Nat) := (List.range (blockCount p+1)).map fun x => p++[x]

theorem count_append (p : List Nat) (x : Nat) :
    blockCount (p++[x]) = max (blockCount p) (x+1) := by
  simp [blockCount,List.foldl_append]

theorem valid (n : Nat) (p : List Nat) (hp : p ∈ partitions n) :
    p.length = n ∧ blockCount p ≤ n ∧
    ∀ a < blockCount p, a ∈ p := by
  induction n generalizing p with
  | zero =>
    have z : p = [] := by simpa [partitions] using hp
    simp [z,blockCount]
  | succ n ih =>
    change p ∈ (partitions n).flatMap next at hp
    obtain ⟨q,hq,hchild⟩ := List.mem_flatMap.mp hp
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hchild
    subst p
    have hi : x ≤ blockCount q := by have := List.mem_range.mp hx <;> omega
    obtain ⟨hlen,hbound,hfull⟩ := ih q hq
    rw [count_append]
    refine ⟨by simp [hlen],by omega,?_⟩
    intro a ha
    by_cases h : a < blockCount q
    · simp [hfull a h]
    · have ax : a = x := by omega
      simp [ax]

private theorem length_flat {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = mass (fun x => (f x).length) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass,ih]

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => factorial n * (n+1)

theorem enumeration_bound (n : Nat) : (partitions n).length ≤ factorial n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((partitions n).flatMap next).length ≤ _
    rw [length_flat, factorial]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (n+1) ih)
    apply mass_le
    intro p hp
    simpa [next] using Nat.succ_le_succ (valid n p hp).2.1

theorem fuel_step (fuel : Nat) (g : Graph) (i : Nat) :
    coeffFuel (fuel+1) g i =
      if g.order ≤ 1 then (if i = 0 then 1 else 0) else
      if 2*i ≥ g.order-1 then 0 else
      properZ fuel g (g.order-1-i) - properZ fuel g i := rfl

/-- At most 8! candidate flats on eight vertices. Induction on the fuel
    allows every positive summand to use one smaller quotient rank. -/
theorem small_quotient (fuel : Nat) (g : Graph) (i : Nat) (n : g.order ≤ 8) :
    coeffFuel fuel g i ≤ (2^28)^(g.order-1) := by
  induction fuel generalizing g i with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [fuel_step]
    by_cases trivial : g.order ≤ 1
    · rw [ite_eq_left trivial, Nat.sub_eq_zero_of_le trivial, Nat.pow_zero]
      split <;> decide
    rw [ite_eq_right trivial]
    split
    · exact Nat.zero_le _
    · apply Nat.le_trans (Nat.sub_le _ _)
      rw [FlatSupport.proper_eq]
      have count : (FlatSupport.flats g).length ≤ 2^28 := by
        unfold FlatSupport.flats
        apply Nat.le_trans (List.length_filter_le ..)
        apply Nat.le_trans (enumeration_bound g.order)
        have h : ∀ k : Fin 9, factorial k.val ≤ 2^28 := by decide
        exact h ⟨g.order,by omega⟩
      have power (a b : Nat) (hab : a ≤ b) : (2^28 : Nat)^a ≤ (2^28)^b :=
        Nat.pow_le_pow_right (by decide) hab
      have each (p : List Nat) (hp : p ∈ FlatSupport.flats g) :
          FlatSupport.term fuel g (g.order-1-i) p ≤ (2^28)^(g.order-2) := by
        have hk := FlatSupport.proper_order hp
        unfold FlatSupport.term
        split
        · apply Nat.le_trans (ih (quotient g p) _ (by change blockCount p ≤ 8 <;> omega))
          apply power
          change blockCount p-1 ≤ g.order-2
          omega
        · exact Nat.zero_le _
      have h := Nat.le_trans (mass_le each) (Nat.mul_le_mul_right _ count)
      have e : g.order-1 = (g.order-2)+1 := by omega
      apply Nat.le_trans h
      simp [e,Nat.pow_succ,Nat.mul_comm]

theorem uniform_small_quotient (fuel : Nat) (g : Graph) (i : Nat) (h : g.order ≤ 8) :
    coeffFuel fuel g i ≤ 2^196 := by
  apply Nat.le_trans (small_quotient fuel g i h)
  have check : ∀ k : Fin 9, (2^28 : Nat)^(k.val-1) ≤ 2^196 := by decide
  exact check ⟨g.order,by omega⟩

end GraphicKL.PartitionSums
