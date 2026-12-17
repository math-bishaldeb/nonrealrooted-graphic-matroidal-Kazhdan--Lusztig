import GraphicKL.LatticePolynomial

namespace GraphicKL.LatticeCharacteristic
open LatticePolynomial
noncomputable section
open Classical

private abbrev S {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum

theorem linear {α : Type} (xs : List α) (f h : α → Int) :
    S xs (fun x => f x+h x) = S xs f + S xs h := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a+h a) + S xs _ = (f a+S xs f) + (h a+S xs h)
    rw [ih]
    grind

theorem difference {α : Type} (xs : List α) (f h : α → Int) :
    S xs (fun x => f x-h x) = S xs f - S xs h := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a-h a) + S xs _ = (f a+S xs f) - (h a+S xs h)
    rw [ih]
    grind

theorem sameSum {α : Type} {xs : List α} {f h : α → Int}
    (eq : ∀ x ∈ xs, f x=h x) : S xs f = S xs h :=
  by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change f x + S xs f = h x + S xs h
      rw [eq x (by simp), ih (fun y hy => eq y (by simp [hy]))]

theorem emptySum {α : Type} (xs : List α) : S xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (Int.zero_add _).trans ih

theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    S xs (fun x => S ys (f x)) = S ys (fun y => S xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (emptySum ys).symm
  | cons x xs ih =>
    change S ys (f x) + S xs (fun a => S ys (f a)) =
      S ys (fun y => f x y + S xs (fun a => f a y))
    rw [ih,linear]

private theorem scaleLeft {α : Type} (xs : List α) (b : Int) (f : α → Int) :
    b*S xs f = S xs (fun x => b*f x) := by
  induction xs with
  | nil => simp [S]
  | cons x xs ih =>
    change b*(f x+S xs f)=b*f x+S xs _
    rw [Int.mul_add,ih]

private theorem scaleRight {α : Type} (xs : List α) (b : Int) (f : α → Int) :
    S xs f*b = S xs (fun x => f x*b) := by
  rw [Int.mul_comm (S xs f) b,scaleLeft]
  exact sameSum (fun x _ => Int.mul_comm b (f x))

theorem deltaSum {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (x : α) (f : α → Int) : S xs (fun y => if x=y then f y else 0) =
      if x ∈ xs then f x else 0 := by
  induction xs with
  | nil => simp [S]
  | cons y ys ih =>
    obtain ⟨fresh,ny⟩ := List.nodup_cons.mp nd
    change (if x=y then f y else 0) + S ys _ = _
    rw [ih ny]
    by_cases xy : x=y <;> by_cases member : x ∈ ys <;> simp_all

noncomputable def delta {α : Type} (x y : α) : Int := by
  classical
  exact if x=y then 1 else 0

/-- μ(x,y) = δ(x,y) − Σ_{x<t} μ(t,y). Strictly increasing flat rank
    bounds the number of terms in any contributing chain. -/
noncomputable def muFuel {α : Type} (L : Ranked α) : Nat → α → α → Int
  | 0, _, _ => 0
  | f+1, x, y => delta x y - S (above L x) (fun t => muFuel L f t y)

noncomputable def mobius {α : Type} (L : Ranked α) (x y : α) : Int :=
  muFuel L (L.topRank-L.rank x+1) x y

private theorem aboveFacts {α : Type} {L : Ranked α} {x y : α} (hy : y ∈ above L x) :
    y ∈ L.entries ∧ L.below x y ∧ L.rank x < L.rank y := by
  exact (mem_above L x y).mp hy

private theorem rank_drop {α : Type} {L : Ranked α}
    (bounded : ∀ y ∈ L.entries, L.rank y ≤ L.topRank)
    {x y : α} (hy : y ∈ above L x) :
    L.topRank - L.rank y < L.topRank - L.rank x := by
  obtain ⟨mem, _, lt⟩ := aboveFacts hy
  have cap := bounded y mem
  grind

private theorem muStable {α : Type} (L : Ranked α)
    (bounded : ∀ y ∈ L.entries, L.rank y ≤ L.topRank) (s t : Nat) (x y : α)
    (hs : L.topRank-L.rank x<s) (ht : L.topRank-L.rank x<t) :
    muFuel L s x y = muFuel L t x y := by
  induction s generalizing t x with
  | zero => exact False.elim (Nat.not_lt_zero _ hs)
  | succ s ih =>
    cases t with
    | zero => exact False.elim (Nat.not_lt_zero _ ht)
    | succ t =>
      change delta x y - S _ _ = delta x y - S _ _
      apply congrArg (delta x y - ·)
      apply sameSum
      intro z hz
      have lt := rank_drop bounded hz
      exact ih t z (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hs))
        (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ ht))

theorem mobius_recurrence {α : Type} (L : Ranked α)
    (bounded : ∀ y ∈ L.entries, L.rank y ≤ L.topRank) (x y : α) :
    mobius L x y = delta x y - S (above L x) (fun t => mobius L t y) := by
  change delta x y - S _ _ = delta x y - S _ _
  apply congrArg (delta x y - ·)
  apply sameSum
  intro t ht
  exact muStable L bounded (L.topRank - L.rank x) (L.topRank - L.rank t + 1)
    t y (rank_drop bounded ht) (Nat.lt_succ_self _)

noncomputable def total {α : Type} (L : Ranked α) (f : α → Int) (x : α) : Int :=
  f x + S (above L x) f

/-- Ordinary finite-poset Möbius inversion, coefficient by coefficient. -/
theorem inversion {α : Type} (L : Ranked α)
    (bounded : ∀ y ∈ L.entries, L.rank y ≤ L.topRank) (nd : L.entries.Nodup)
    (h : α → Int) {x : α} (hx : x ∈ L.entries) :
    S L.entries (fun y => mobius L x y * total L h y) = h x := by
  classical
  let b := total L h
  have aux (n : Nat) (u : α) (mem : u ∈ L.entries) (cap : L.topRank-L.rank u<n) :
      S L.entries (fun y => muFuel L n u y * b y) = h u := by
    induction n generalizing u with
    | zero => exact False.elim (Nat.not_lt_zero _ cap)
    | succ n ih =>
      have splitRow : S L.entries (fun y => muFuel L (n+1) u y*b y) =
          S L.entries (fun y => if u=y then b y else 0) -
          S L.entries (fun y => S (above L u) (fun t => muFuel L n t y*b y)) := by
        rw [← difference]
        apply sameSum
        intro y _
        change (delta u y-S (above L u) (fun t => muFuel L n t y))*b y = _
        rw [Int.sub_mul,scaleRight]
        by_cases eq : u=y <;> simp [delta,eq]
      rw [splitRow,deltaSum L.entries nd u b,ite_eq_left mem,swap]
      have tailSum : S (above L u) (fun t => S L.entries (fun y => muFuel L n t y*b y)) =
          S (above L u) h := by
        apply sameSum
        intro t ht
        have facts := aboveFacts ht
        exact ih t facts.1 (Nat.lt_of_lt_of_le (rank_drop bounded ht) (Nat.le_of_lt_succ cap))
      rw [tailSum]
      change (h u + S (above L u) h) - S (above L u) h = h u
      grind
  exact aux (L.topRank - L.rank x + 1) x hx (Nat.lt_succ_self _)

noncomputable def intervalRel {α : Type} (L : Ranked α) (x y : α) : Prop :=
  x=y ∨ y ∈ above L x

/-- Coefficient of t^d in χ_[x,y](t) = Σ_{t≤y} μ(x,t) t^(r(y)−r(t)).
    In a ranked poset μ(x,t) vanishes unless x≤t. -/
noncomputable def chi {α : Type} (L : Ranked α) (x y : α) (d : Nat) : Int := by
  classical
  exact S L.entries fun t =>
    if intervalRel L t y ∧ L.rank y-L.rank t=d then mobius L x t else 0

/-- [t^i] Σ_y χ_[x,y](t) P_y(t), with the degree of χ summed explicitly. -/
noncomputable def epw {α : Type} (L : Ranked α) (a : α → Nat → Int) (x : α) (i : Nat) :=
  S L.entries fun y => S (List.range (i+1)) fun d => chi L x y d * a y (i-d)

private noncomputable def term {α : Type} (L : Ranked α) (a : α → Nat → Int)
    (t y : α) (i : Nat) : Int := by
  classical
  exact if intervalRel L t y ∧ L.rank y-L.rank t ≤ i then a y (i-(L.rank y-L.rank t)) else 0

theorem expand_epw {α : Type} (L : Ranked α) (a : α → Nat → Int) (x : α) (i : Nat) :
    epw L a x i = S L.entries (fun t => mobius L x t * S L.entries (fun y => term L a t y i)) := by
  classical
  have byDegree (y : α) : S (List.range (i+1)) (fun d => chi L x y d*a y (i-d)) =
      S L.entries (fun t => mobius L x t * term L a t y i) := by
    have inter (d : Nat) : chi L x y d * a y (i-d) =
        S L.entries (fun t => (if intervalRel L t y ∧ L.rank y-L.rank t=d then mobius L x t else 0)*a y (i-d)) :=
      scaleRight _ _ _
    rw [sameSum (fun d _ => inter d),swap]
    apply sameSum
    intro t _
    let k := L.rank y-L.rank t
    by_cases rel : intervalRel L t y
    · have per : S (List.range (i+1)) (fun d =>
          (if intervalRel L t y ∧ L.rank y-L.rank t=d then mobius L x t else 0)*a y (i-d)) =
          S (List.range (i+1)) (fun d => if k=d then mobius L x t*a y (i-d) else 0) := by
        apply sameSum
        intro d _
        change (if intervalRel L t y ∧ k = d then mobius L x t else 0) * a y (i-d) = _
        by_cases eq : k = d <;> simp [rel, eq]
      rw [per,deltaSum _ List.nodup_range]
      by_cases within : k ≤ i
      · have mem : k ∈ List.range (i+1) := List.mem_range.mpr (Nat.lt_succ_of_le within)
        have ok : intervalRel L t y ∧ L.rank y - L.rank t ≤ i := ⟨rel, within⟩
        rw [ite_eq_left mem, term, ite_eq_left ok]
      · have mem : k ∉ List.range (i+1) :=
          fun hk => within (Nat.le_of_lt_succ (List.mem_range.mp hk))
        have bad : ¬(intervalRel L t y ∧ L.rank y - L.rank t ≤ i) := fun h => within h.2
        rw [ite_eq_right mem, term, ite_eq_right bad, Int.mul_zero]
    · have bad : ¬(intervalRel L t y ∧ L.rank y - L.rank t ≤ i) := fun h => rel h.1
      rw [term, ite_eq_right bad, Int.mul_zero]
      refine Eq.trans ?_ (emptySum (List.range (i+1)))
      apply sameSum
      intro d _
      simp [rel]
  rw [epw]
  rw [sameSum (fun y _ => byDegree y),swap]
  apply sameSum
  intro t _
  exact (scaleLeft _ _ _).symm


theorem mobius_support {α : Type} (L : Ranked α)
    (trans : ∀ u v w, intervalRel L u v → intervalRel L v w → intervalRel L u w)
    {x y : α} (outside : ¬intervalRel L x y) : mobius L x y = 0 := by
  classical
  have aux (n : Nat) (u : α) (bad : ¬intervalRel L u y) : muFuel L n u y=0 := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      have ne : u≠y := fun e => bad (Or.inl e)
      have sums : S (above L u) (fun t => muFuel L n t y) = 0 := by
        rw [← emptySum (above L u)]
        apply sameSum
        intro t ht
        exact ih t (fun rel => bad (trans u t y (Or.inr ht) rel))
      simp [muFuel,delta,ne,sums]
  exact aux _ x outside

theorem chi_interval {α : Type} (L : Ranked α)
    (trans : ∀ u v w, intervalRel L u v → intervalRel L v w → intervalRel L u w)
    (x y : α) (d : Nat) : chi L x y d =
    S L.entries (fun t => if intervalRel L x t ∧ intervalRel L t y ∧ L.rank y-L.rank t=d
                          then mobius L x t else 0) := by
  classical
  apply sameSum
  intro t _
  by_cases h : intervalRel L x t
  · simp [h]
  · simp [h,mobius_support L trans h]

theorem filter_sum {α : Type} (xs : List α) (pred : α → Bool) (f : α → Int) :
    S xs (fun y => if pred y then f y else 0) = S (xs.filter pred) f := by
  induction xs with
  | nil => rfl
  | cons y ys ih => cases e : pred y <;> simp [S,e] at ih ⊢ <;> exact ih

private theorem row_action {α : Type} (L : Ranked α) (nd : L.entries.Nodup)
    (a : α → Nat → Int) {t : α} (ht : t ∈ L.entries) (i : Nat) :
    S L.entries (fun y => term L a t y i) = a t i + proper L a t i := by
  classical
  let pred := fun y => if L.below t y ∧ L.rank t < L.rank y then true else false
  let w := fun y => if L.rank y-L.rank t≤i then a y (i-(L.rank y-L.rank t)) else 0
  have rel : ∀ y ∈ L.entries, term L a t y i =
      (if t=y then a y i else 0) + (if pred y then w y else 0) := by
    intro y hy
    by_cases eq : t=y
    · subst y
      simp [term,intervalRel,pred]
    · by_cases adj : L.below t y ∧ L.rank t<L.rank y
      · have mem : y ∈ above L t := (mem_above L t y).mpr ⟨hy, adj⟩
        have inside : intervalRel L t y := Or.inr mem
        have yes : pred y = true := ite_eq_left adj
        rw [ite_eq_right eq, ite_eq_left yes, Int.zero_add]
        simp only [term, inside, true_and, w]
      · have away : y ∉ above L t := fun mem => adj ((aboveFacts mem).2)
        have outside : ¬intervalRel L t y := fun h => h.elim eq away
        have no : pred y = false := ite_eq_right adj
        simp [term, outside, eq, no]
  rw [sameSum rel,linear,deltaSum _ nd,ite_eq_left ht,filter_sum] <;> rfl

noncomputable def reverseFamily {α : Type} (L : Ranked α) (a : α → Nat → Int)
    (x : α) (i : Nat) := if i≤corank L x then a x (corank L x-i) else 0

/-- Reversal of P in each contraction's own rank. -/
noncomputable def reverseP {α : Type} (L : Ranked α) (x : α) (i : Nat) : Int :=
  if i≤corank L x then coeff L x (corank L x-i) else 0

private theorem rank_shift {α : Type} {L : Ranked α}
    (bounded : ∀ y ∈ L.entries, L.rank y ≤ L.topRank)
    {x y : α} (hy : y ∈ above L x) :
    corank L x = corank L y + (L.rank y - L.rank x) := by
  obtain ⟨mem, _, lt⟩ := aboveFacts hy
  have cap := bounded y mem
  change L.topRank - L.rank x = L.topRank - L.rank y + (L.rank y - L.rank x)
  grind

private theorem reverse_row {α : Type} (L : Ranked α)
    (bounded : ∀ y ∈ L.entries, L.rank y≤L.topRank) (a : α → Nat → Int)
    (x : α) (i : Nat) (hi : i≤corank L x) :
    S (above L x) (fun y => reverseFamily L a y i) = proper L a x (corank L x-i) := by
  rw [proper]
  apply sameSum
  intro y hy
  have ranks := rank_shift bounded hy
  by_cases h : i ≤ corank L y
  · have shift : L.rank y-L.rank x ≤ corank L x-i := by grind
    have idx : corank L y-i = corank L x-i-(L.rank y-L.rank x) := by grind
    simp only [reverseFamily, ite_eq_left h, ite_eq_left shift, idx]
  · have shift : ¬L.rank y-L.rank x ≤ corank L x-i := by grind
    simp only [reverseFamily, ite_eq_right h, ite_eq_right shift]

private theorem coeff_above {α : Type} (L : Ranked α) (x : α) (i : Nat)
    (hi : corank L x<i) : coeff L x i=0 := by
  by_cases z : corank L x=0
  · have nz : i ≠ 0 := by grind
    rw [rank_zero L x z i, ite_eq_right nz]
  · exact high_degree L x i (Nat.pos_of_ne_zero z) (by grind)

theorem total_reverse {α : Type} (L : Ranked α)
    (bound : ∀ y ∈ L.entries, L.rank y≤L.topRank) (t : α) (i : Nat) :
    total L (fun y => reverseP L y i) t = zCoeff L t i := by
  change reverseFamily L (coeff L) t i +
    S (above L t) (fun y => reverseFamily L (coeff L) y i) = zCoeff L t i
  by_cases hi : i ≤ corank L t
  · rw [reverse_row L bound (coeff L) t i hi, reverseFamily, ite_eq_left hi]
    exact (symmetry L t i hi bound).symm
  · have tailSum : S (above L t) (fun y => reverseFamily L (coeff L) y i) = 0 := by
      refine Eq.trans ?_ (emptySum (above L t))
      apply sameSum
      intro y hy
      have ranks := rank_shift bound hy
      have out : ¬i ≤ corank L y := by grind
      simp only [reverseFamily, ite_eq_right out]
    have vanish : proper L (coeff L) t i = 0 := by
      rw [proper]
      refine Eq.trans ?_ (emptySum (above L t))
      apply sameSum
      intro y hy
      have ranks := rank_shift bound hy
      have d : L.rank y-L.rank t ≤ i := by grind
      have past : corank L y < i-(L.rank y-L.rank t) := by grind
      simp only [ite_eq_left d, coeff_above L y _ past]
    rw [tailSum, reverseFamily, ite_eq_right hi, zCoeff, vanish,
      coeff_above L t i (Nat.lt_of_not_ge hi)]

/-- The explicit characteristic-polynomial recurrence at a flat x, in
    coefficient degree i. The right side multiplies χ_[x,y] by P_[y,top]
    and sums over the enumerated flats y and all degrees d ≤ i. -/
theorem epw_recurrence {α : Type} (L : Ranked α)
    (bounded : ∀ y ∈ L.entries, L.rank y≤L.topRank) (nd : L.entries.Nodup)
    {x : α} (hx : x ∈ L.entries) (i : Nat) :
    reverseP L x i = epw L (coeff L) x i := by
  rw [expand_epw]
  have eq : S L.entries (fun t => mobius L x t * S L.entries (fun y => term L (coeff L) t y i)) =
      S L.entries (fun t => mobius L x t * total L (fun y => reverseP L y i) t) := by
    apply sameSum
    intro t ht
    apply congrArg (mobius L x t * ·)
    rw [row_action L nd _ ht i,total_reverse L bounded t i] <;> rfl
  rw [eq]
  exact (inversion L bounded nd (fun y => reverseP L y i) hx).symm

theorem inverse_total {α : Type} (L : Ranked α)
    (bounded : ∀ y ∈ L.entries, L.rank y ≤ L.topRank) (nd : L.entries.Nodup)
    (h : α → Int) {x : α} (hx : x ∈ L.entries) :
    total L (fun t => S L.entries (fun y => mobius L t y*h y)) x = h x := by
  have leading : S L.entries (fun y => mobius L x y*h y) =
      h x - S (above L x) (fun t => S L.entries (fun y => mobius L t y*h y)) := by
    have first : S L.entries (fun y => if x=y then h y else 0) = h x :=
      (deltaSum L.entries nd x h).trans (ite_eq_left hx)
    rw [← first]
    rw [swap (above L x) L.entries,← difference]
    apply sameSum
    intro y _
    rw [mobius_recurrence L bounded,Int.sub_mul,scaleRight]
    by_cases eq : x=y <;> simp [delta,eq]
  change S L.entries (fun y => mobius L x y * h y) +
    S (above L x) (fun t => S L.entries (fun y => mobius L t y * h y)) = h x
  rw [leading, Int.sub_add_cancel]

/-- EPW uniqueness on actual elements of the finite enumeration. The input
    uses the classical interval characteristic polynomials over ℤ. -/
theorem unique_epw {α : Type} (L : Ranked α)
    (bounded : ∀ y ∈ L.entries, L.rank y≤L.topRank) (nd : L.entries.Nodup)
    (a : α → Nat → Int)
    (base : ∀ x ∈ L.entries, corank L x=0 → ∀ i, a x i = if i=0 then 1 else 0)
    (degree : ∀ x ∈ L.entries, 0<corank L x → ∀ i, corank L x≤2*i → a x i=0)
    (law : ∀ x ∈ L.entries, ∀ i, reverseFamily L a x i = epw L a x i)
    {x : α} (hx : x ∈ L.entries) (i : Nat) : coeff L x i = a x i := by
  have solve (u : α) (hu : u ∈ L.entries) (j : Nat) :
      total L (fun t => reverseFamily L a t j) u = a u j + proper L a u j := by
    let b := fun y => S L.entries (fun z => term L a y z j)
    have atFlat (y : α) (hy : y ∈ L.entries) :
        reverseFamily L a y j = S L.entries (fun w => mobius L y w*b w) :=
      (law y hy j).trans (expand_epw L a y j)
    have swapTop : total L (fun t => reverseFamily L a t j) u =
        total L (fun y => S L.entries (fun w => mobius L y w*b w)) u := by
      change reverseFamily L a u j + S (above L u) (fun t => reverseFamily L a t j) =
        S L.entries (fun w => mobius L u w * b w) +
          S (above L u) (fun y => S L.entries (fun w => mobius L y w * b w))
      rw [atFlat u hu]
      apply congrArg (_ + ·)
      exact sameSum (fun t ht => atFlat t (aboveFacts ht).1)
    rw [swapTop,inverse_total L bounded nd b hu]
    exact row_action L nd a hu j
  have low (u : α) (hu : u ∈ L.entries) (j : Nat) (hj : 2*j<corank L u) :
      a u j = proper L a u (corank L u-j) - proper L a u j := by
    have eq := solve u hu j
    have hj' : j ≤ corank L u := by grind
    have zero := degree u hu (by grind) (corank L u-j) (by grind)
    change reverseFamily L a u j + S (above L u) (fun t => reverseFamily L a t j) =
      a u j + proper L a u j at eq
    rw [reverse_row L bounded a u j hj', reverseFamily, ite_eq_left hj', zero, Int.zero_add] at eq
    rw [eq]
    grind
  have aux (n : Nat) (u : α) (hu : u ∈ L.entries) (hn : corank L u<n) (j : Nat) :
      coeff L u j = a u j := by
    induction n generalizing u j with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ n ih =>
      by_cases z : corank L u=0
      · rw [rank_zero L u z j,base u hu z j]
      by_cases high : corank L u ≤ 2*j
      · have pos := Nat.pos_of_ne_zero z
        rw [high_degree L u j pos high, degree u hu pos j high]
      have sums (s : Nat) : proper L (coeff L) u s = proper L a u s := by
        apply sameSum
        intro t ht
        have fact := aboveFacts ht
        have lt : corank L t < corank L u := rank_drop bounded ht
        have smaller : corank L t < n := Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hn)
        have all := ih t fact.1 smaller
        simp only [all]
      have hj := Nat.lt_of_not_ge high
      rw [low_degree L u j hj, low u hu j hj, sums, sums]
  exact aux (corank L x + 1) x hx (Nat.lt_succ_self _) i

end
end GraphicKL.LatticeCharacteristic
