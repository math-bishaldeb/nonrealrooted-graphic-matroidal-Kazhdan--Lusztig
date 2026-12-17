import GraphicKL.LeadingFlats
import GraphicKL.LowRankCount
import GraphicKL.Localization

namespace GraphicKL.FiveSums
open PartitionSums CompleteQuotients FlatSupport

abbrev W := witness
def slots := 8^32 * 100353^8

def covered (p : List Nat) : Bool :=
  (List.range (blockCount p)).all fun b =>
    (List.range 32).any fun v => p[v]? == some b

def two (p : List Nat) := decide (blockCount p ≤ 2)
def six (p : List Nat) := decide (blockCount p = 6) && covered p
def other (p : List Nat) := decide (blockCount p ≤ 6) && !(six p)
private abbrev countFlats (g : Graph) (q : List Nat → Bool) : Nat :=
  ((flats g).filter q).length

def howMany (q : List Nat → Bool) : Nat := ((flats W).filter q).length

/-- Cardinalities of explicit classes of witness flats. The entries carry
    no KL coefficients. -/
structure Counts : Prop where
  twoBlocks : howMany two ≤ slots * extensions 240
  sixCore : howMany six ≤ 6^32 * extensions 60
  others : howMany other ≤ slots * extensions 84

theorem covered_clique (p : List Nat) (hp : p ∈ flats W) (ok : covered p = true) :
    IsClique (quotient W p) := by
  have mem : p ∈ partitions W.order := (List.mem_filter.mp hp).1
  have len := (valid W.order p mem).1
  have pick (b : Nat) (hb : b < blockCount p) : ∃ u, u < 32 ∧ u ∈ members p b := by
    have h := List.all_eq_true.mp ok b (List.mem_range.mpr hb)
    obtain ⟨u,hu,eq⟩ := List.any_eq_true.mp h
    have tiny := List.mem_range.mp hu
    exact ⟨u,tiny,mem_members.mpr ⟨by rw [len,order_eq] <;> omega,by simpa using eq⟩⟩
  intro a ha b hb ne
  obtain ⟨x,hx,mx⟩ := pick a ha
  obtain ⟨y,hy,my⟩ := pick b hb
  have a' := (mem_members.mp mx).2
  have b' := (mem_members.mp my).2
  have xy : x ≠ y := by
    intro e
    subst y
    exact ne (Option.some.inj (a'.symm.trans b'))
  simp only [quotient, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  refine ⟨ne, x, mx, y, my, ?_⟩
  change (if x < 32 then
    if y < 32 then x != y else isSpoke x y
  else if y < 32 then isSpoke y x else false) = true
  simp only [ite_eq_left hx, ite_eq_left hy, bne_iff_ne]
  exact xy

private theorem bound_by_classes {α : Type} (xs : List α) (f : α → Nat)
    (u v : α → Bool) (a b : Nat) (h : ∀ x ∈ xs,
      f x ≤ (if u x then a else 0) + (if v x then b else 0)) :
    mass f xs ≤ (xs.filter u).length*a + (xs.filter v).length*b := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (by simp [hy]))
    have head := h x (by simp)
    change f x + mass f xs ≤ _
    cases eu : u x <;> cases ev : v x <;> simp [eu, ev, Nat.succ_mul] at head ⊢ <;> omega

private abbrev mirrorSum (g : Graph) (fuel j : Nat) : Nat :=
  properZ fuel g (g.order - 1 - j)

def H (j : Nat) := properZ W.order W (W.order-1-j)

section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

attribute [local irreducible] witness partitions FlatSupport.flats properZ coeffFuel

/-- All mirrors needed for the low-degree subtractions have index at most three.
    The special class always contracts to the six-clique. -/
private theorem mirrored_classes_for (g : Graph) (fuel j : Nat)
    (hj : 1 ≤ j) (endJ : j ≤ 3) (rank : j < g.order - 1) (fuelBound : 6 < fuel)
    (clique : ∀ p ∈ flats g, covered p = true → IsClique (quotient g p)) :
    mirrorSum g fuel j ≤ countFlats g six * 15 + countFlats g other * 2^196 := by
  change properZ fuel g (g.order - 1 - j) ≤
    ((flats g).filter six).length * 15 + ((flats g).filter other).length * 2^196
  rw [mirrored_eq (g := g) fuel j (by omega) rank]
  apply bound_by_classes
  intro p hp
  change (if j + 1 ≤ blockCount p ∧ blockCount p ≤ 2*j then
    coeffFuel fuel (quotient g p) (blockCount p - 1 - j) else 0) ≤ _
  by_cases win : j + 1 ≤ blockCount p ∧ blockCount p ≤ 2*j
  · rw [ite_eq_left win]
    by_cases s : six p = true
    · have e : blockCount p = 6 ∧ covered p = true := by simpa [six] using s
      have jj : j = 3 := by omega
      have q : (quotient g p).order = 6 := e.1
      have t := table_correct fuel (quotient g p) (blockCount p - 1 - j)
        (clique p hp e.2) (by rw [q] <;> omega)
        (by rw [q]; exact fuelBound)
      rw [t, q, e.1, jj]
      simp [s, other, table]
    · have alt : other p = true := by simp [other, s] <;> omega
      have n : (quotient g p).order ≤ 8 := by
        change blockCount p ≤ 8
        omega
      simpa [s, alt] using uniform_small_quotient fuel (quotient g p) (blockCount p - 1 - j) n
  · rw [ite_eq_right win]
    exact Nat.zero_le _

private theorem mirror_one_for (g : Graph) (fuel : Nat) (rank : 1 < g.order - 1) :
    mirrorSum g fuel 1 ≤ countFlats g two * 2^196 := by
  change properZ fuel g (g.order - 1 - 1) ≤ ((flats g).filter two).length * 2^196
  rw [mirrored_eq (g := g) fuel 1 (by omega) rank]
  have bound := bound_by_classes (flats g) (mirroredTerm fuel g 1) two (fun _ => false)
    (2^196) 0 (by
      intro p _
      change (if 1 + 1 ≤ blockCount p ∧ blockCount p ≤ 2*1 then
        coeffFuel fuel (quotient g p) (blockCount p - 1 - 1) else 0) ≤ _
      by_cases win : 1 + 1 ≤ blockCount p ∧ blockCount p ≤ 2*1
      · rw [ite_eq_left win]
        have ok : two p = true := by simp [two] <;> omega
        have h := uniform_small_quotient fuel (quotient g p) (blockCount p - 1 - 1)
          (by change blockCount p ≤ 8; omega)
        simpa [ok] using h
      · rw [ite_eq_right win]
        exact Nat.zero_le _)
  simpa only [Nat.mul_zero, Nat.add_zero] using bound

private theorem mirror_order_bounds (g : Graph) (n j : Nat) (eq : g.order = n)
    (rank : j < n - 1) (fuel : 6 < n) : j < g.order - 1 ∧ 6 < g.order := by
  rw [eq]
  exact ⟨rank, fuel⟩

private theorem mirror_one (twoCount : howMany two ≤ slots * extensions 240) :
    H 1 ≤ slots * extensions 240 * 2^196 := by
  change mirrorSum W W.order 1 ≤ slots * extensions 240 * 2^196
  have bounds := mirror_order_bounds W 100384 1 order_eq (by omega) (by omega)
  exact Nat.le_trans (mirror_one_for W W.order bounds.1)
    (Nat.mul_le_mul_right (2^196) twoCount)

end

private def total := 6^32 * extensions 60 * 15 + slots * extensions 84 * 2^196

private theorem extensions_pos (loss : Nat) : 1 ≤ extensions loss := by
  change 0 < (2 : Nat)^(32 * (3136 - loss))
  exact Nat.pow_pos (by omega)

private theorem extensions_mono_loss {a b : Nat} (h : a ≤ b) :
    extensions b ≤ extensions a := by
  change (2 : Nat)^(32 * (3136 - b)) ≤ 2^(32 * (3136 - a))
  exact Nat.pow_le_pow_right (by omega) (by omega)


section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

attribute [local irreducible] witness partitions FlatSupport.flats properZ coeffFuel extensions

private theorem mirror_max_for (g : Graph) (fuel j x y : Nat)
    (pos : 1 ≤ j) (hi : j ≤ 3) (rank : j < g.order - 1) (fuelBound : 6 < fuel)
    (clique : ∀ p ∈ flats g, covered p = true → IsClique (quotient g p))
    (sixCount : countFlats g six ≤ x) (otherCount : countFlats g other ≤ y) :
    mirrorSum g fuel j ≤ x * 15 + y * 2^196 :=
  Nat.le_trans (mirrored_classes_for g fuel j pos hi rank fuelBound clique)
    (Nat.add_le_add (Nat.mul_le_mul_right 15 sixCount)
      (Nat.mul_le_mul_right (2^196) otherCount))

private theorem mirror_max (c : Counts) (j : Nat) (pos : 1 ≤ j) (hi : j ≤ 3) :
    H j ≤ total := by
  have bounds := mirror_order_bounds W 100384 j order_eq (by omega) (by omega)
  exact mirror_max_for W W.order j (6^32 * extensions 60) (slots * extensions 84)
    pos hi bounds.1 bounds.2 covered_clique c.sixCore c.others

private theorem product_pos {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ a * b :=
  Nat.mul_le_mul ha hb

private theorem scalar_for (a b k p u v x y z : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) (hx : 1 ≤ x) (hz : 1 ≤ z)
    (hyx : y ≤ x) (hbp : b*k ≤ p) (hup : u*(b*k) ≤ p)
    (hvp : v*(a*15 + b*k) ≤ p) :
    a*x*15 + b*y*k ≤ 15*a*x + p*y ∧
    1 ≤ a*x*15 + b*y*k ∧ 1 ≤ b*z*k ∧
    u*(b*z*k) ≤ p*z ∧ v*(a*x*15 + b*y*k) ≤ p*x := by
  have reorder (m n r : Nat) : m*n*r = (m*r)*n := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  refine ⟨?_, ?_, product_pos (product_pos hb hz) hk, ?_, ?_⟩
  · have firstTerm : a*x*15 = 15*a*x := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [firstTerm, reorder b y k]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right y hbp)
  · have h : 1 ≤ a*x*15 := product_pos (product_pos ha hx) (by omega)
    omega
  · rw [reorder b z k, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right z hup
  · calc
      v*(a*x*15 + b*y*k) ≤ v*(a*x*15 + b*x*k) :=
        Nat.mul_le_mul_left v (Nat.add_le_add (Nat.le_refl _)
          (Nat.mul_le_mul_right k (Nat.mul_le_mul_left b hyx)))
      _ = (v*(a*15 + b*k))*x := by
        rw [reorder a x 15, reorder b x k, ← Nat.add_mul, ← Nat.mul_assoc]
      _ ≤ p*x := Nat.mul_le_mul_right x hvp

end

section

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option exponentiation.threshold 512

private theorem small_scalar_bounds :
    1 ≤ (6 : Nat)^32 ∧ 1 ≤ slots ∧ 1 ≤ (2 : Nat)^196 ∧
    slots * 2^196 ≤ prefactor ∧
    (1+100384*100384)^2 * (slots * 2^196) ≤ prefactor ∧
    (1+100384*100384)^4 * (6^32 * 15 + slots * 2^196) ≤ prefactor := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [slots, prefactor]

end

private theorem scalar_for_extensions (x y z : Nat)
    (hx : 1 ≤ x) (hz : 1 ≤ z) (hyx : y ≤ x) :
    6^32*x*15 + slots*y*2^196 ≤ 15*6^32*x + prefactor*y ∧
    1 ≤ 6^32*x*15 + slots*y*2^196 ∧ 1 ≤ slots*z*2^196 ∧
    (1+100384*100384)^2*(slots*z*2^196) ≤ prefactor*z ∧
    (1+100384*100384)^4*(6^32*x*15 + slots*y*2^196) ≤ prefactor*x := by
  obtain ⟨ha, hb, hk, hbp, hup, hvp⟩ := small_scalar_bounds
  exact scalar_for (6^32) slots (2^196) prefactor ((1+100384*100384)^2)
    ((1+100384*100384)^4) x y z ha hb hk hx hz hyx hbp hup hvp

section

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

attribute [local irreducible] extensions slots prefactor

private theorem scalar :
    total ≤ upper₃ ∧ 1 ≤ total ∧ 1 ≤ slots * extensions 240 * 2^196 ∧
    (1+100384*100384)^2*(slots * extensions 240 * 2^196) ≤ prefactor * extensions 240 ∧
    (1+100384*100384)^4*total ≤ prefactor * extensions 60 := by
  have ext84 : extensions 84 ≤ extensions 60 :=
    extensions_mono_loss (a := 60) (b := 84) (by omega)
  obtain ⟨upper, totalPos, binaryPos, binaryBound, totalBound⟩ :=
    scalar_for_extensions (extensions 60) (extensions 84) (extensions 240)
      (extensions_pos 60) (extensions_pos 240) ext84
  refine ⟨?_, ?_, binaryPos, binaryBound, ?_⟩
  · delta total upper₃
    exact upper
  · delta total
    exact totalPos
  · delta total
    exact totalBound
end

/-- The lifting comparison needed for the actual small-rank witness
    contractions. The zero-index case is proved by constant_le_one_fuel. -/
def LiftThroughThree : Prop := ∀ p ∈ flats W, ∀ j, 1 ≤ j → j ≤ 3 →
    coeffFuel W.order (quotient W p) j ≤ H j

private theorem subtraction {i B : Nat} (small : i ≤ 4) (positive : 1 ≤ B)
    (lift : LiftThroughThree) (hb : ∀ j, 1 ≤ j → j < i → H j ≤ B) :
    witnessZ i ≤ (1+100384*100384)^i*B := by
  have h := LowRankCount.low_sum W W.order i B (by
    intro p hp le
    have ord := proper_order hp
    let j := i-(W.order-blockCount p)
    by_cases z : j = 0
    · change coeffFuel W.order (quotient W p) j ≤ B
      rw [z]
      exact Nat.le_trans (ConstantBound.constant_le_one_fuel _ _) positive
    · have hi : j < i := by dsimp [j] <;> omega
      exact Nat.le_trans (lift p hp j (by omega) (by omega)) (hb j (by omega) hi))
  have power : (1 + W.order * W.order)^i = (1 + 100384*100384)^i := by
    rw [order_eq]
  rw [power] at h
  exact h

theorem low_two_of_binary_count (twoCount : howMany two ≤ slots * extensions 240)
    (lift : LiftThroughThree) : witnessZ 2 ≤ prefactor * extensions 240 := by
  apply Nat.le_trans _ scalar.2.2.2.1
  apply subtraction (by omega) scalar.2.2.1 lift
  intro j hj small
  have eq : j = 1 := by omega
  rw [eq]
  exact mirror_one twoCount

theorem estimates_of_counts_and_lift (c : Counts) (lift : LiftThroughThree) : PartitionEstimates := by
  apply LeadingFlats.estimates_of_upper
  · exact low_two_of_binary_count c.twoBlocks lift
  · have h := Nat.le_trans (mirror_max c 3 (by omega) (by omega)) scalar.1
    change properZ W.order W (W.order - 1 - 3) ≤ upper₃ at h
    have degree : W.order - 1 - 3 = 100380 := by rw [order_eq] <;> omega
    rw [degree] at h
    exact h
  · apply Nat.le_trans _ scalar.2.2.2.2
    apply subtraction (by omega) scalar.2.1 lift
    intro j hj small
    exact mirror_max c j hj (by omega)

theorem gap_of_counts_and_lift (c : Counts) (lift : LiftThroughThree) :
    2^78 * (klCoeff W 3 * klCoeff W 3) < klCoeff W 2 * klCoeff W 4 :=
  gap_of_flatBounds (flatBounds_of_partitionEstimates (estimates_of_counts_and_lift c lift))

theorem main_of_counts_lift_box (c : Counts) (lift : LiftThroughThree)
    (box : Localization.BoxEstimates W) : MainStatement :=
  Localization.main_of_estimates (estimates_of_counts_and_lift c lift) box

end GraphicKL.FiveSums
