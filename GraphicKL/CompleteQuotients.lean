import GraphicKL.PartitionSums

namespace GraphicKL.CompleteQuotients
open PartitionSums

def IsClique (g : Graph) : Prop :=
  ∀ u < g.order, ∀ v < g.order, u ≠ v → g.adj u v = true

theorem mem_members {p : List Nat} {b v : Nat} :
    v ∈ members p b ↔ v < p.length ∧ p[v]? = some b := by simp [members]

private theorem value_index {p : List Nat} {a : Nat} (h : a ∈ p) :
    ∃ v, v ∈ members p a := by
  obtain ⟨v,hv,eq⟩ := List.mem_iff_getElem.mp h
  exact ⟨v,mem_members.mpr ⟨hv,by simp [hv,eq]⟩⟩

theorem clique_quotient {g : Graph} {p : List Nat} (c : IsClique g)
    (hp : p ∈ partitions g.order) : IsClique (quotient g p) := by
  obtain ⟨len,_,full⟩ := valid _ p hp
  intro a ha b hb ne
  obtain ⟨x,hx⟩ := value_index (full a ha)
  obtain ⟨y,hy⟩ := value_index (full b hb)
  have xx := mem_members.mp hx
  have yy := mem_members.mp hy
  have diff : x ≠ y := by intro eq; subst y; grind
  have edge := c x (by omega) y (by omega) diff
  unfold quotient
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  exact ⟨ne,x,hx,y,hy,edge⟩

/-- The neighborhood expansion used in connectedBlock. -/
def advance (g : Graph) (vs seen : List Nat) :=
  vs.filter (fun u => seen.contains u || seen.any (fun v => g.adj v u))

def visits (g : Graph) (vs seen : List Nat) (steps : List Nat) :=
  steps.foldl (fun s _ => advance g vs s) seen

theorem advance_mem {g : Graph} {vs seen : List Nat} {x : Nat} :
    x ∈ advance g vs seen ↔ x ∈ vs ∧ (x ∈ seen ∨ ∃ y ∈ seen, g.adj y x = true) := by
  simp [advance]

theorem persists {g : Graph} {vs seen : List Nat} (steps : List Nat) {x : Nat}
    (hv : x ∈ vs) (hs : x ∈ seen) : x ∈ visits g vs seen steps := by
  induction steps generalizing seen with
  | nil => exact hs
  | cons _ _ ih => exact ih (advance_mem.mpr ⟨hv,Or.inl hs⟩)

private theorem one_step {g : Graph} {r : Nat} {ts : List Nat}
    (all : ∀ u ∈ r::ts, u = r ∨ g.adj r u = true) :
    connectedBlock g (r::ts) = true := by
  change ((r::ts).all (fun x =>
    (visits g (r::ts) [r] (List.range (r::ts).length)).contains x)) = true
  cases he : List.range (r::ts).length with
  | nil => have h := congrArg List.length he; simp at h
  | cons j js =>
    apply List.all_eq_true.mpr
    intro x hx
    have first : x ∈ advance g (r::ts) [r] := by
      apply advance_mem.mpr
      refine ⟨hx,?_⟩
      rcases all x hx with eq | edge
      · exact Or.inl (by simp [eq])
      · exact Or.inr ⟨r,by simp,edge⟩
    simpa [visits] using persists (g := g) js hx first

theorem clique_block {g : Graph} {p : List Nat} (c : IsClique g)
    (hp : p ∈ partitions g.order) (a : Nat) (ha : a < blockCount p) :
    connectedBlock g (members p a) = true := by
  obtain ⟨len,_,full⟩ := valid _ p hp
  obtain ⟨v,hv⟩ := value_index (full a ha)
  cases eq : members p a with
  | nil => simp [eq] at hv
  | cons r ts =>
    apply one_step
    intro u hu
    have hr : r ∈ members p a := by simp [eq]
    have h₁ := (mem_members.mp hr).1
    have h₂ := (mem_members.mp (show u ∈ members p a by simpa [eq] using hu)).1
    by_cases e : u = r
    · exact Or.inl e
    · exact Or.inr (c r (by omega) u (by omega) (Ne.symm e))

/-- A restricted-growth prefix with k blocks has k old labels and one new
    label available. Collect all continuations by their final block counts. -/
def collect (f : Nat → Nat) : Nat → Nat → Nat
  | 0,k => f k
  | n+1,k => k * collect f n k + collect f n (k+1)

private theorem range_sum (f : Nat → Nat) (k : Nat) :
    mass (fun x => f (max k (x+1))) (List.range (k+1)) = k*f k + f (k+1) := by
  rw [List.range_succ, append_mass]
  have h : mass (fun x => f (max k (x+1))) (List.range k) =
      mass (fun _ => f k) (List.range k) := by
    apply mass_congr
    intro x hx
    have hx' := List.mem_range.mp hx
    rw [Nat.max_eq_left (by omega)]
  rw [h]
  have rep (xs : List Nat) : mass (fun _ => f k) xs = xs.length * f k := by
    induction xs with
    | nil => simp [mass]
    | cons x xs ih => simp [mass] at ih; simp [mass,ih,Nat.succ_mul,Nat.add_comm]
  rw [rep]
  simp [mass]

theorem sum_by_blocks (f : Nat → Nat) (n : Nat) :
    mass (fun p => f (blockCount p)) (partitions n) = collect f n 0 := by
  have aux (s rem : Nat) :
      mass (fun p => collect f rem (blockCount p)) (partitions s) = collect f (s+rem) 0 := by
    induction s generalizing rem with
    | zero => simp [mass,partitions,blockCount]
    | succ s ih =>
      change mass _ ((partitions s).flatMap next) = _
      rw [flat_mass, Nat.succ_add, ← Nat.add_succ]
      rw [← ih (rem+1)]
      apply mass_congr
      intro p _
      simpa [next, mass, List.map_map, Function.comp_def, count_append, collect] using
        range_sum (fun k => collect f rem k) (blockCount p)
  simpa [collect] using aux n 0

def table (n i : Nat) : Nat :=
  if i = 0 then 1 else match n,i with
    | 4,1 => 1 | 5,1 => 5 | 6,1 => 16 | 6,2 => 15
    | 7,1 => 42 | 7,2 => 175 | 8,1 => 99 | 8,2 => 1225 | 8,3 => 735 | _,_ => 0

def entry (n d k : Nat) : Nat :=
  if k < n ∧ n-k ≤ d then table k (d-(n-k)) else 0

private theorem table_step : ∀ n : Fin 9, ∀ i : Fin 4, 1 < n.val → 2*i.val < n.val-1 →
    table n.val i.val =
      collect (entry n.val (n.val-1-i.val)) n.val 0 - collect (entry n.val i.val) n.val 0 := by
  decide

theorem mass_filter {α : Type} (ps : List α) (test : α → Bool) (f : α → Nat) :
    mass f (ps.filter test) = mass (fun p => if test p then f p else 0) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h : test p <;> simp [mass] at ih <;> simp [mass,h,ih]

/-- This computation uses the same graph recurrence as the witness, with
    quotient coefficients grouped by block count before arithmetic. -/
theorem table_correct (fuel : Nat) (g : Graph) (i : Nat) (c : IsClique g)
    (hn : g.order ≤ 8) (hf : g.order < fuel) :
    coeffFuel fuel g i = table g.order i := by
  induction fuel generalizing g i with
  | zero => omega
  | succ fuel ih =>
    rw [fuel_step]
    by_cases trivial : g.order ≤ 1
    · rw [ite_eq_left trivial]
      have eq : g.order = 0 ∨ g.order = 1 := by omega
      rcases eq with h | h <;> simp [table, h]
    rw [ite_eq_right trivial]
    by_cases hi : 2 * i ≥ g.order - 1
    · rw [ite_eq_left hi]
      have nonzero : i ≠ 0 := by omega
      simp only [table, ite_eq_right nonzero]
      split <;> omega
    rw [ite_eq_right hi]
    have z (d : Nat) :
        properZ fuel g d = collect (entry g.order d) g.order 0 := by
      rw [FlatSupport.proper_eq, ← sum_by_blocks]
      change mass (FlatSupport.term fuel g d) (FlatSupport.flats g) =
        mass (fun p => entry g.order d (blockCount p)) (partitions g.order)
      unfold FlatSupport.flats
      rw [mass_filter]
      apply mass_congr
      intro p hp
      have ok : (List.range (blockCount p)).all
          (fun a => connectedBlock g (members p a)) = true := by
        apply List.all_eq_true.mpr
        intro a ha
        exact clique_block c hp a (List.mem_range.mp ha)
      by_cases lt : blockCount p < g.order
      · have ht (j : Nat) := ih (quotient g p) j (clique_quotient c hp)
            (by change blockCount p ≤ 8; omega)
            (by change blockCount p < fuel; omega)
        by_cases shift : g.order - blockCount p ≤ d
        · have hterm :
              coeffFuel fuel (quotient g p) (d - (g.order - blockCount p)) =
                table (blockCount p) (d - (g.order - blockCount p)) :=
            ht (d - (g.order - blockCount p))
          simpa [ok, lt, entry, FlatSupport.term, shift] using hterm
        · simp [ok, lt, entry, FlatSupport.term, shift]
      · simp [ok, lt, entry]
    rw [z, z]
    have orderBound : g.order < 9 := by omega
    have indexBound : i < 4 := by omega
    have orderPositive : 1 < g.order := by omega
    have belowHalf : 2 * i < g.order - 1 := by omega
    exact (table_step ⟨g.order, orderBound⟩ ⟨i, indexBound⟩
      orderPositive belowHalf).symm

end GraphicKL.CompleteQuotients
