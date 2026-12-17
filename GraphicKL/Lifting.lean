import GraphicKL.FlatConnectivity
import GraphicKL.Palindromic
import GraphicKL.FiveSums

namespace GraphicKL.Lifting
open PartitionSums FlatSupport ComposeFlats FlatConnectivity CompleteQuotients

theorem distinct_codes (n : Nat) : (partitions n).Nodup := by
  induction n with
  | zero => simp [partitions]
  | succ n ih =>
    change ((partitions n).flatMap next).Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p _
      change ((List.range (blockCount p + 1)).map (fun a => p ++ [a])).Nodup
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ List.nodup_range
      intro a b ab eq
      have rev : a :: p.reverse = b :: p.reverse := by
        simpa using congrArg List.reverse eq
      exact ab (List.cons.inj rev).1
    · apply List.Pairwise.imp _ ih
      intro p q ne x hx y hy eq
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      have rev := congrArg List.reverse eq
      have e : p.reverse = q.reverse := by simpa using (show (a::p.reverse).tail = (b::q.reverse).tail by
        have h : a::p.reverse = b::q.reverse := by simpa using rev
        rw [h])
      exact ne (by simpa using congrArg List.reverse e)

private theorem push {p : List Nat} {n a : Nat} (hp : p ∈ partitions n)
    (h : a ≤ blockCount p) : p ++ [a] ∈ partitions (n + 1) :=
  List.mem_flatMap.mpr
    ⟨p, hp, List.mem_map.mpr ⟨a, List.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩⟩

private theorem pop {p : List Nat} {n : Nat} (h : p ∈ partitions (n + 1)) :
    ∃ s ∈ partitions n, ∃ a, a ≤ blockCount s ∧ p = s ++ [a] := by
  obtain ⟨s, hs, hc⟩ := List.mem_flatMap.mp h
  obtain ⟨a, ha, eq⟩ := List.mem_map.mp hc
  have bound : a < blockCount s + 1 := List.mem_range.mp ha
  exact ⟨s, hs, a, Nat.le_of_lt_succ bound, eq.symm⟩


private theorem num_labels {g : Graph} {p q : List Nat} (hp : p ∈ partitions g.order)
    (len : q.length = blockCount p) : blockCount (fuse p q) = blockCount q :=
  (congrArg Graph.order (quotient_agrees hp len)).symm

private theorem map_eq_on {α β : Type} (xs : List α) (f g : α → β)
    (same : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [same x (by simp), ih (fun y hy => same y (by simp [hy]))]

theorem fuse_code (n : Nat) {p q : List Nat} (hp : p ∈ partitions n)
    (hq : q ∈ partitions (blockCount p)) : fuse p q ∈ partitions n := by
  induction n generalizing p q with
  | zero =>
    have z : p = [] := by simpa [partitions] using hp
    simp [z,fuse,partitions]
  | succ n ih =>
    obtain ⟨s,hs,a,ha,rfl⟩ := pop hp
    let g : Graph := ⟨n,fun _ _ => false⟩
    by_cases old : a < blockCount s
    · have eq' : blockCount (s++[a]) = blockCount s := by
        rw [count_append, Nat.max_eq_left (by omega : a + 1 ≤ blockCount s)]
      rw [eq'] at hq
      have len := (valid _ _ hq).1
      have aq : a < q.length := by rw [len]; exact old
      have z : q[a] ∈ q := List.getElem_mem ..
      have cap : q[a] < blockCount q := (count_le q _).mp (Nat.le_refl _) _ z
      have cnt := num_labels (g := g) hs len
      have step := push (ih hs hq) (show q[a] ≤ blockCount (fuse s q) by
        rw [cnt]
        exact Nat.le_of_lt cap)
      simpa [fuse,aq] using step
    · have fresh : a = blockCount s := by omega
      have eq' : blockCount (s++[a]) = blockCount s+1 := by
        rw [count_append, fresh, Nat.max_eq_right (Nat.le_succ _)]
      rw [eq'] at hq
      obtain ⟨t,ht,b,hb,rfl⟩ := pop hq
      have len := (valid _ _ ht).1
      have cnt := num_labels (g := g) hs len
      have same : fuse s (t++[b]) = fuse s t := by
        change s.map (fun x => (t ++ [b])[x]?.getD 0) = s.map (fun x => t[x]?.getD 0)
        apply map_eq_on
        intro x hx
        have bound : x < blockCount s := (count_le s _).mp (Nat.le_refl _) x hx
        have xt : x < t.length := by rw [len]; exact bound
        rw [List.getElem?_append_left xt]
      have endval : (t++[b])[a]? = some b := by
        have ea : a = t.length := fresh.trans len.symm
        simp [ea]
      have step := push (ih hs ht) (show b ≤ blockCount (fuse s t) by
        rw [cnt]
        exact hb)
      have expanded : fuse (s++[a]) (t++[b]) =
          fuse s (t++[b]) ++ [((t++[b])[a]?).getD 0] := by simp [fuse]
      rw [expanded, same, endval] <;> exact step

theorem fuse_flat {g : Graph} (sym : Symmetric g) {p q : List Nat}
    (hp : p ∈ flats g) (hq : q ∈ flats (quotient g p)) : fuse p q ∈ flats g := by
  have pc : p ∈ partitions g.order := (List.mem_filter.mp hp).1
  have qc : q ∈ partitions (blockCount p) := (List.mem_filter.mp hq).1
  have n := num_labels pc (valid _ _ qc).1
  have n₁ := proper_order hp
  have n₂ : blockCount q < blockCount p := proper_order hq
  apply List.mem_filter.mpr
  refine ⟨fuse_code _ pc qc,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨by omega,fun b hb => connected_fiber sym hp hq b (by have := List.mem_range.mp hb; omega)⟩

/-- Summation over the image of an injection. Splitting the target list at
    its selected occurrence avoids needing an ordered injection. -/
theorem mass_inj {α β : Type} (src : List α) (dst : List β) (f : α → β)
    (w : β → Nat) (nd : src.Nodup) (into : ∀ x ∈ src, f x ∈ dst)
    (inj : ∀ x ∈ src, ∀ y ∈ src, f x = f y → x=y) :
    mass (fun x => w (f x)) src ≤ mass w dst := by
  induction src generalizing dst with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨nx,ns⟩ := List.nodup_cons.mp nd
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (into x (by simp))
    subst dst
    have incl (y : α) (hy : y ∈ xs) : f y ∈ l++r := by
      have mem := into y (by simp [hy])
      have ne : f y ≠ f x := by
        intro e
        have yx := inj y (by simp [hy]) x (by simp) e
        exact nx (yx ▸ hy)
      simpa [ne] using mem
    have tail := ih (l++r) ns incl (fun y hy z hz =>
      inj y (by simp [hy]) z (by simp [hz]))
    rw [append_mass] at tail
    rw [append_mass]
    change w (f x) + mass (fun y => w (f y)) xs ≤ mass w l + (w (f x)+mass w r)
    omega

section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem quota {g : Graph} {p : List Nat} (hp : p ∈ flats g)
    (j : Nat) (small : 2*j < (quotient g p).order-1) (pos : 0 < j) :
    coeffFuel g.order (quotient g p) j ≤ properZ (quotient g p).order (quotient g p)
      ((quotient g p).order-1-j) := by
  let q := quotient g p
  have oq : q.order < g.order := proper_order hp
  have half : 2*j < q.order - 1 := small
  have nontrivial : 1 < q.order := by omega
  change coeffFuel g.order q j ≤ properZ q.order q (q.order - 1 - j)
  rw [Palindromic.fuel_irrel g.order (q.order + 1) q j oq (Nat.lt_succ_self _)]
  change klCoeff q j ≤ properZ q.order q (q.order - 1 - j)
  rw [split_coefficient nontrivial half]
  exact Nat.sub_le _ _

theorem lift {g : Graph} (sym : Symmetric g) {p : List Nat} (hp : p ∈ flats g)
    (j : Nat) (pos : 0 < j) :
    coeffFuel g.order (quotient g p) j ≤ properZ g.order g (g.order-1-j) := by
  let k := quotient g p
  have kg : k.order < g.order := proper_order hp
  change coeffFuel g.order k j ≤ properZ g.order g (g.order - 1 - j)
  have jnz : j ≠ 0 := by omega
  by_cases tiny : k.order ≤ 1
  · cases h : g.order with
    | zero => exact Nat.zero_le _
    | succ fuel =>
      change coeffFuel (fuel+1) k j ≤ _
      simp only [fuel_step, ite_eq_left tiny, ite_eq_right jnz, Nat.zero_le]
  by_cases high : k.order - 1 ≤ 2*j
  · calc
      coeffFuel g.order k j = 0 :=
        ConstantBound.high_eq_zero g.order k j (by omega) high
      _ ≤ _ := Nat.zero_le _
  have half : 2*j < k.order - 1 := by omega
  have rankK : j < k.order - 1 := by omega
  have rankG : j < g.order - 1 := by omega
  have initial : coeffFuel g.order k j ≤ properZ k.order k (k.order - 1 - j) :=
    quota hp j half pos
  apply Nat.le_trans initial
  rw [mirrored_eq (g := k) k.order j pos rankK, mirrored_eq (g := g) g.order j pos rankG]
  let weight := mirroredTerm g.order g j
  have pc : p ∈ partitions g.order := (List.mem_filter.mp hp).1
  have qc {q : List Nat} (mq : q ∈ flats k) : q.length = blockCount p :=
    (valid _ _ (show q ∈ partitions k.order from (List.mem_filter.mp mq).1)).1
  have same (q : List Nat) (mq : q ∈ flats k) :
      mirroredTerm k.order k j q = weight (fuse p q) := by
    have eq := quotient_agrees pc (qc mq)
    have cnt := num_labels pc (qc mq)
    have rank : (quotient k q).order < k.order := proper_order mq
    have rankG : (quotient k q).order < g.order := Nat.lt_trans rank kg
    change mirroredTerm k.order k j q = mirroredTerm g.order g j (fuse p q)
    simp only [mirroredTerm, cnt, ← eq]
    by_cases active : j + 1 ≤ blockCount q ∧ blockCount q ≤ 2*j
    · simp only [ite_eq_left active]
      exact Palindromic.fuel_irrel k.order g.order (quotient k q) _ rank rankG
    · simp only [ite_eq_right active]
  have nd : (flats k).Nodup := (distinct_codes k.order).filter _
  rw [show ((flats k).map (mirroredTerm k.order k j)).sum =
      mass (fun q => weight (fuse p q)) (flats k) from PartitionSums.mass_congr same]
  exact mass_inj _ _ _ weight nd (fun q h => fuse_flat sym hp h)
    (fun _ h₁ _ h₂ eq => injective_on_quotient_codes pc (qc h₁) (qc h₂) eq)

end

private theorem witness_adj_formula (u v : Nat) :
    witness.adj u v =
      (if u < 32 then
        if v < 32 then u != v else isSpoke u v
      else if v < 32 then isSpoke v u else false) := rfl

private theorem witness_symmetric : Symmetric witness := by
  intro u v
  rw [witness_adj_formula u v, witness_adj_formula v u]
  by_cases hu : u < 32 <;> by_cases hv : v < 32
  · simp only [ite_eq_left hu, ite_eq_left hv]
    by_cases eq : u = v
    · subst v
      rfl
    · have uv : (u != v) = true := by simpa only [bne_iff_ne] using eq
      have vu : (v != u) = true := by simpa only [bne_iff_ne] using Ne.symm eq
      exact uv.trans vu.symm
  · simp only [ite_eq_left hu, ite_eq_right hv]
  · simp only [ite_eq_right hu, ite_eq_left hv]
  · simp only [ite_eq_right hu, ite_eq_right hv]

section

set_option maxHeartbeats 1000000
set_option maxRecDepth 8196

attribute [local irreducible] witness partitions FlatSupport.flats coeffFuel properZ klCoeff

theorem witness_lift : FiveSums.LiftThroughThree := by
  delta FiveSums.LiftThroughThree
  intro p hp j hj _
  delta FiveSums.H
  exact lift witness_symmetric hp j hj


theorem gap_of_counts (h : FiveSums.Counts) :
    2^78 * (klCoeff FiveSums.W 3 * klCoeff FiveSums.W 3) <
      klCoeff FiveSums.W 2 * klCoeff FiveSums.W 4 :=
  FiveSums.gap_of_counts_and_lift h witness_lift

end

end GraphicKL.Lifting
