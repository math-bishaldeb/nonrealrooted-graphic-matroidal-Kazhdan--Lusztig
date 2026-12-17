import GraphicKL.SignedKL
import GraphicKL.SignedClique

namespace GraphicKL.SignedGap
open PartitionSums FlatSupport FiveSums Palindromic CompleteQuotients
open CompletedBounds ComposeFlats FlatConnectivity

section SignedGapProofs
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- A symmetric integral bound with a nonnegative radius. -/
def Within (v : Int) (r : Nat) : Prop := -(r:Int) ≤ v ∧ v ≤ (r:Int)

theorem zero (r : Nat) : Within 0 r := by
  simp only [Within]
  grind
theorem widen {v : Int} {r s : Nat} (a : Within v r) (h : r ≤ s) : Within v s := by
  simp only [Within] at *
  grind
theorem sub {u v : Int} {r s : Nat} (h : Within u r) (k : Within v s) :
    Within (u-v) (r+s) := by
  simp only [Within, Int.natCast_add] at *
  grind

theorem massWithin {α : Type} (xs : List α) (f : α → Int) (ok : α → Bool)
    (K : Nat) (h : ∀ x ∈ xs, if ok x then Within (f x) K else f x=0) :
    Within ((xs.map f).sum) ((xs.filter ok).length*K) := by
  induction xs with
  | nil => simp [Within]
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    cases e : ok x <;> simp [e,Within,Nat.succ_mul,Int.natCast_add] at head tail ⊢ <;> grind

private theorem within_nat {n r : Nat} (h : n ≤ r) : Within (n:Int) r := by
  have le : (n:Int) ≤ (r:Int) := Int.ofNat_le.mpr h
  have nonneg : 0 ≤ (n:Int) := Int.natCast_nonneg _
  have rad : 0 ≤ (r:Int) := Int.natCast_nonneg _
  exact ⟨by grind, le⟩

private theorem oneWithin (r : Nat) (h : 0 < r) : Within 1 r := by
  simp only [Within]
  grind

private theorem filter_all {α : Type} (xs : List α) :
    xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem factorial_step (k : Nat) :
    factorial k ≤ factorial (k+1) := by
  rw [factorial]
  calc
    factorial k = factorial k*1 := (Nat.mul_one _).symm
    _ ≤ factorial k*(k+1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le k))

private theorem factorial_mono {n m : Nat} (h : n ≤ m) :
    factorial n ≤ factorial m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (factorial_step _)

private theorem factorial_cap (n : Nat) (h : n ≤ 8) :
    factorial n ≤ 2^16 :=
  Nat.le_trans (factorial_mono h) (by simp [factorial])

private theorem base_case (g : Graph) (j r : Nat)
    (tiny : g.order ≤ 1) (pos : 0 < r) :
    Within (SignedKL.coeff g j) r := by
  rw [SignedKL.rank_zero g tiny j]
  by_cases z : j = 0
  · rw [ite_eq_left z]
    exact oneWithin r pos
  · rw [ite_eq_right z]
    exact zero r

private theorem small (g : Graph) (i : Nat) (cap : g.order ≤ 8) :
    Within (SignedKL.coeff g i) (2^196) := by
  suffices scale : ∀ n, ∀ x : Graph, x.order ≤ n → x.order ≤ 8 → ∀ j,
      Within (SignedKL.coeff x j) ((2^17)^x.order) by
    exact widen (scale g.order g (Nat.le_refl _) cap i)
      (Nat.le_trans (Nat.pow_le_pow_right (by simp) cap) (by simp))
  intro n
  induction n with
  | zero =>
    intro x size _ j
    exact base_case x j _ (Nat.le_trans size (by simp))
      (Nat.pow_pos (by simp))
  | succ n ih =>
    intro x size bound j
    by_cases tiny : x.order ≤ 1
    · exact base_case x j _ tiny (Nat.pow_pos (by simp))
    have rank : 1 < x.order := Nat.lt_of_not_ge tiny
    by_cases hi : x.order-1 ≤ 2*j
    · rw [SignedKL.high_degree x rank j hi]
      exact zero _
    have low : 2*j < x.order-1 := Nat.lt_of_not_ge hi
    rw [SignedKL.low_degree x rank j low]
    let C := (2^17)^((x.order)-1)
    have each (d : Nat) : Within (SignedKL.proper SignedKL.coeff x d) (2^16*C) := by
      let val := fun p => if x.order-blockCount p ≤ d then
        SignedKL.coeff (quotient x p) (d-(x.order-blockCount p)) else 0
      have check := massWithin (flats x) val (fun _ => true) C (by
        intro p hp
        have less := proper_order hp
        have qn : (quotient x p).order ≤ n :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le less size)
        have q8 : (quotient x p).order ≤ 8 :=
          Nat.le_trans (Nat.le_of_lt less) bound
        have qr : (quotient x p).order ≤ x.order-1 := by
          change blockCount p ≤ x.order-1
          grind
        change Within (val p) C
        by_cases h : x.order-blockCount p ≤ d
        · simp only [val, ite_eq_left h]
          exact widen (ih (quotient x p) qn q8 _)
            (Nat.pow_le_pow_right (by simp) qr)
        · simp only [val, ite_eq_right h]
          exact zero _)
      rw [filter_all] at check
      have cnt : (flats x).length ≤ 2^16 :=
        Nat.le_trans (List.length_filter_le _ _)
          (Nat.le_trans (enumeration_bound x.order) (factorial_cap x.order bound))
      change Within (SignedKL.proper SignedKL.coeff x d) ((flats x).length*C) at check
      exact widen check (Nat.mul_le_mul_right C cnt)
    have h := sub (each (x.order-1-j)) (each j)
    apply widen h
    have order : x.order = (x.order-1)+1 := by grind
    have mul : 2^16+2^16 = (2^17:Nat) := by rfl
    change 2^16*C+2^16*C ≤ (2^17)^x.order
    rw [← Nat.add_mul,mul,Nat.mul_comm]
    have expr : (2^17)^x.order = C*(2^17) := by
      calc
        (2^17)^x.order = (2^17)^((x.order-1)+1) :=
          congrArg (fun n => (2^17:Nat)^n) order
        _ = C*(2^17) := Nat.pow_succ ..
    exact Nat.le_of_eq expr.symm

def val (g : Graph) (d : Nat) (p : List Nat) : Int :=
  if g.order-blockCount p ≤ d then SignedKL.coeff (quotient g p) (d-(g.order-blockCount p)) else 0

theorem mirror_val {g : Graph} (j : Nat) (pos : 0<j) (_hi : j<g.order-1)
    {p : List Nat} (hp : p∈flats g) :
    val g (g.order-1-j) p =
      if j+1 ≤ blockCount p ∧ blockCount p ≤ 2*j then
        SignedKL.coeff (quotient g p) (blockCount p-1-j) else 0 := by
  have n := proper_order hp
  by_cases lo : j+1 ≤ blockCount p
  · have subok : g.order-blockCount p ≤ g.order-1-j := by grind
    have index : g.order-1-j-(g.order-blockCount p)=blockCount p-1-j := by grind
    rw [val,ite_eq_left subok,index]
    by_cases ok : blockCount p ≤ 2*j
    · simp [lo,ok]
    · simp [lo,ok]
      exact SignedKL.high_degree _ (by change 1<blockCount p; grind) _
        (by change blockCount p-1 ≤ 2*(blockCount p-1-j); grind)
  · simp [val,lo,show ¬(g.order-blockCount p ≤ g.order-1-j) by grind]

def countAt (g : Graph) (k : Nat) :=
  ((flats g).filter (fun p => decide (blockCount p ≤ k))).length

private theorem count_contraction {g : Graph} (sym : Symmetric g)
    {p : List Nat} (hp : p∈flats g) (k : Nat) :
    countAt (quotient g p) k ≤ countAt g k := by
  let G := quotient g p
  let ok := fun q => decide (blockCount q ≤ k)
  let src := (flats G).filter ok
  let dst := (flats g).filter ok
  have validP : p ∈ partitions g.order := (List.mem_filter.mp hp).1
  have len {q : List Nat} (hq : q∈src) : q.length=blockCount p := by
    have e : q∈flats G := (List.mem_filter.mp hq).1
    exact (PartitionSums.valid _ q (List.mem_filter.mp e).1).1
  have nd : src.Nodup := ((Lifting.distinct_codes _).filter _).filter _
  have hin (q : List Nat) (hq : q∈src) : fuse p q ∈ dst := by
    have both := List.mem_filter.mp hq
    have eq := congrArg Graph.order (quotient_agrees validP (len hq))
    change blockCount q = blockCount (fuse p q) at eq
    exact List.mem_filter.mpr ⟨Lifting.fuse_flat sym hp both.1,by
      change decide (blockCount (fuse p q) ≤ k)=true
      rw [← eq]; exact both.2⟩
  have b := Lifting.mass_inj src dst (fuse p) (fun _ => 1) nd hin (fun q hq v hv h =>
    injective_on_quotient_codes validP (len hq) (len hv) h)
  have one (xs : List (List Nat)) : mass (fun _ => 1) xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [mass] at ih ⊢; grind
  change mass (fun _ => 1) src ≤ mass (fun _ => 1) dst at b
  change src.length ≤ dst.length
  simpa only [one] using b

theorem descendants {g : Graph} (hg : Below witness g) :
    Symmetric g ∧ g.order ≤ witness.order ∧
      ∀ k, countAt g k ≤ countAt witness k := by
  induction hg with
  | top =>
    refine ⟨?_, Nat.le_refl _, fun _ => Nat.le_refl _⟩
    intro u v

    by_cases x : u < 32 <;> by_cases y : v < 32

    · by_cases e : u = v
      · subst v
        rfl
      · have uv : (u != v) = true := by
          exact bne_iff_ne.mpr e

        have vu : (v != u) = true := by
          exact bne_iff_ne.mpr (Ne.symm e)

        simp only [witness, ite_eq_left x, ite_eq_left y, uv, vu]

    · simp [witness, x, y]
    · simp [witness, x, y]
    · simp [witness, x, y]

  | contract _ hp ih =>
    exact ⟨
      quotient_symmetric ih.1 _,
      Nat.le_trans (Nat.le_of_lt (proper_order hp)) ih.2.1,
      fun k =>
        Nat.le_trans
          (count_contraction ih.1 hp k)
          (ih.2.2 k)
    ⟩


def base := 1 + 100384*100384
def D := 2^196
def number (k : Nat) := countAt witness k

private theorem high_radius {g : Graph} (hg : Below witness g) (i : Nat)
    (pos : 0<i) (hi : i<g.order-1) (cap : i≤4) :
    Within (SignedKL.proper SignedKL.coeff g (g.order-1-i)) (number (2*i)*D) := by
  let test := fun p => decide (blockCount p≤2*i)
  have h := massWithin (flats g) (val g (g.order-1-i)) test D (by
    intro p hp
    rw [mirror_val i pos hi hp]
    by_cases ok : blockCount p ≤ 2*i
    · simp only [test,decide_eq_true_eq,ite_eq_left ok]
      by_cases l : i+1≤blockCount p
      · simp [ok,l]
        exact small _ _ (by change blockCount p ≤ 8; grind)
      · simp [ok,l,zero]
    · simp [ok,test])
  exact widen h (Nat.mul_le_mul_right D ((descendants hg).2.2 (2*i)))

private theorem low_radius {g : Graph} (hg : Below witness g) (i C : Nat)
    (h : ∀ p ∈ flats g, ∀ j < i, Within (SignedKL.coeff (quotient g p) j) C) :
    Within (SignedKL.proper SignedKL.coeff g i) (base^i*C) := by
  let test := fun p => decide (g.order ≤ blockCount p+i)
  have hmass := massWithin (flats g) (val g i) test C (by
    intro p hp
    have less := proper_order hp
    by_cases yes : g.order ≤ blockCount p+i
    · simp only [test,yes,decide_true,ite_true]
      rw [val,ite_eq_left (by grind)]
      exact h p hp _ (by grind)
    · simp [test,yes,val,show ¬g.order-blockCount p≤i by grind])
  have nd : ((flats g).filter test).Nodup := ((Lifting.distinct_codes _).filter _).filter _
  have le := List.Nodup.length_le_of_subset nd (l₂ := (partitions g.order).filter test) (by
    intro p hp
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hp
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp h₁).1,h₂⟩)
  have sz := (descendants hg).2.1
  rw [order_eq] at sz
  have baseLe : 1+g.order*g.order ≤ base := Nat.add_le_add_left (Nat.mul_le_mul sz sz) 1
  exact widen hmass (Nat.mul_le_mul_right C (Nat.le_trans le
    (Nat.le_trans (LowRankCount.partitions_low_rank g.order i) (Nat.pow_le_pow_left baseLe i))))

def budget : Nat → Nat
  | 0 => 1
  | n+1 => budget n + number (2*(n+1))*D + base^(n+1)*budget n

private theorem budget_mono {i j : Nat} (le : i≤j) : budget i ≤ budget j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    change _ ≤ budget _ + _ + _
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem descendant_radius {g : Graph} (hg : Below witness g) (i : Nat) (cap : i≤4) :
    Within (SignedKL.coeff g i) (budget i) := by
  let P := fun j => ∀ {k : Graph}, Below witness k → j≤4 →
    Within (SignedKL.coeff k j) (budget j)
  have all (m : Nat) : P m := by
    apply Nat.strongRecOn (motive := P) m
    intro i ih g hg cap
    cases i with
    | zero => exact SignedClique.constant g
    | succ j =>
      by_cases tiny : g.order ≤ 1
      · rw [SignedKL.rank_zero _ tiny]; simp only [Nat.succ_ne_zero,ite_false]; exact zero _
      by_cases high : g.order-1 ≤ 2*(j+1)
      · rw [SignedKL.high_degree _ (by grind) _ high]; exact zero _
      rw [SignedKL.low_degree _ (by grind) _ (by grind)]
      have lower := low_radius hg (j+1) (budget j) (by
        intro p hp l hl
        exact widen (ih l hl (.contract hg hp) (by grind)) (budget_mono (by grind)))
      exact widen (sub (high_radius hg (j+1) (by grind) (by grind) cap) lower)
        (by
          change _ ≤ budget j + _ + _
          exact Nat.add_le_add_right (Nat.le_add_left _ _) _)
  exact all i hg cap

theorem low_witness (i : Nat) (pos : 0<i) (cap : i≤4) :
    Within (SignedKL.proper SignedKL.coeff witness i) (base^i*budget (i-1)) :=
  low_radius .top _ _ (fun p hp j hj => widen
    (descendant_radius (.contract .top hp) j (by grind)) (budget_mono (by grind)))

private def bad (i : Nat) (p : List Nat) : Bool :=
  decide (blockCount p ≤ 2*i) && !(covered p)

private def loss (i : Nat) := if i=2 then 132 else if i=3 then 84 else 38

private theorem bad_count (i : Nat) (index : i=2 ∨ i=3 ∨ i=4) :
    howMany (bad i) ≤ slots * extensions (loss i) := by
  have bounds : ∀ p ∈ flats witness, bad i p = true →
      blockCount p ≤ 8 ∧ (blockCount p ≤ 8 ∨ covered p = true) ∧
      PageExtensions.weightedCrossings (Encoding.read (Encoding.coreCode p))
        corePairs ≤ 32*(3136-loss i) := by
    intro p hp test
    have e : blockCount p ≤ 2*i ∧ covered p = false := by
      simpa [bad] using test
    have active_lt : (active p).length < blockCount p := by
      by_cases h : (active p).length < blockCount p
      · exact h
      · have incl : (List.range (blockCount p)).length ≤ (active p).length := by
          rw [List.length_range]
          exact Nat.le_of_not_gt h
        have all : covered p = true :=
          List.all_eq_true.mpr (full_filter _ (meets p) incl)
        rw [all] at e
        cases e.2
    have labels (u : Nat) (hu : u<32) :
        Encoding.read (Encoding.coreCode p) u ∈ active p := by
      rw [Encoding.core_read _ hu]
      have uord : u < witness.order := by rw [order_eq]; grind
      obtain ⟨hb,hit⟩ := Encoding.own hp u uord
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hb,List.any_eq_true.mpr
        ⟨u,List.mem_range.mpr hu,?_⟩⟩
      simpa using (mem_members.mp hit).2
    have cap : blockCount p ≤ 8 := by
      rcases index with rfl|rfl|rfl <;> grind
    have activeCap : (active p).length ≤ 7 :=
      Nat.le_of_lt_succ (Nat.lt_of_lt_of_le active_lt cap)
    have nd : (active p).Nodup := List.nodup_range.filter _
    have aff := ColumnCharges.affine_core_bound _ (active p) nd labels activeCap
    refine ⟨cap,Or.inl cap,?_⟩
    rcases index with rfl|rfl|rfl <;> simp [loss] <;> grind
  have counted := Encoding.count (bad i) 8 8 (32*(3136-loss i)) bounds
  have hs : 8^32 * (100352+1)^8 = slots := rfl
  have he : (2:Nat)^(32*(3136-loss i)) = extensions (loss i) := rfl
  change howMany (bad i) ≤ (8^32*(100352+1)^8)*2^(32*(3136-loss i)) at counted
  rw [hs, he] at counted
  exact counted

private theorem sum_diff {α : Type} (xs : List α) (a : α → Int) (b : α → Nat) :
    (xs.map a).sum - ((xs.map b).sum : Int) =
      (xs.map fun x => a x - (b x : Int)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add]; grind

def errorRadius (i : Nat) := slots*extensions (loss i)*(D+D)

/-- At mirror indices 2,3,4 the two recursions agree termwise on every
    core-covered partition. The only possible discrepancy comes from the
    lower-loss-count class of partitions with a singleton page. -/
theorem mirror_difference (i : Nat) (index : i=2 ∨ i=3 ∨ i=4) :
    Within (SignedKL.proper SignedKL.coeff witness (witness.order-1-i) - (FiveSums.H i : Int))
      (errorRadius i) := by
  let d := witness.order-1-i
  let a := val witness d
  let b := term witness.order witness d
  let err := fun p => a p - (b p : Int)
  have pos : 0<i := by
    rcases index with rfl|rfl|rfl <;> simp
  have hi : i<witness.order-1 := by
    rw [order_eq]
    rcases index with rfl|rfl|rfl <;> simp
  have each (p : List Nat) (hp : p∈flats witness) :
      if bad i p then Within (err p) (D+D) else err p=0 := by
    have ha := mirror_val i pos hi hp
    have hb := term_eq witness.order i pos hi hp
    have hr := proper_order hp
    change term witness.order witness (witness.order-1-i) p =
      (if i+1 ≤ blockCount p ∧ blockCount p ≤ 2*i then
        coeffFuel witness.order (quotient witness p) (blockCount p-1-i) else 0) at hb
    change (if bad i p then Within
      (val witness (witness.order-1-i) p -
        (term witness.order witness (witness.order-1-i) p : Int)) (D+D)
      else val witness (witness.order-1-i) p -
        (term witness.order witness (witness.order-1-i) p : Int) = 0)
    rw [ha,hb]
    by_cases win : i+1 ≤ blockCount p ∧ blockCount p ≤ 2*i
    · simp only [ite_eq_left win]
      have cap : (quotient witness p).order ≤ 8 := by change blockCount p≤8; grind
      by_cases yes : covered p = true
      · have good := SignedClique.agree (quotient witness p) (blockCount p-1-i)
          (FiveSums.covered_clique _ hp yes) cap
        have fuel := Palindromic.fuel_irrel ((quotient witness p).order+1) witness.order
          (quotient witness p) (blockCount p-1-i) (Nat.lt_succ_self _) hr
        have eq := good.trans (congrArg (fun u : Nat => (u : Int)) fuel)
        simp [bad,yes,eq]
      · have t : bad i p=true := by simp [bad,win.2,yes]
        rw [ite_eq_left t]
        have n := uniform_small_quotient witness.order (quotient witness p) (blockCount p-1-i) cap
        have s := small (quotient witness p) (blockCount p-1-i) cap
        have sn : Within (SignedKL.coeff (quotient witness p) (blockCount p-1-i)) D := s
        have nn : Within (coeffFuel witness.order (quotient witness p) (blockCount p-1-i) : Int) D :=
          within_nat n
        exact sub sn nn
    · simp only [ite_eq_right win, Int.natCast_zero, Int.sub_zero]
      cases h : bad i p
      · simp
      · simp only [ite_true]
        exact zero _
  have total := massWithin (flats witness) err (bad i) (D+D) each
  have id : SignedKL.proper SignedKL.coeff witness d - (FiveSums.H i : Int) =
      ((flats witness).map err).sum := by
    rw [H, proper_eq]
    exact sum_diff _ a b
  rw [id]
  exact widen total (Nat.mul_le_mul_right _ (bad_count i index))

def N₂ := slots * extensions 240
def N₄ := slots * extensions 84
def N₆ := 6^32 * extensions 60 + slots * extensions 84
def R₁ := 1 + N₂*D + base
def R₂ := R₁ + N₄*D + base^2*R₁
def R₃ := R₂ + N₆*D + base^3*R₂

theorem numeric_budgets : budget 1 ≤ R₁ ∧ budget 2 ≤ R₂ ∧ budget 3 ≤ R₃ := by
  have N2 : number 2 ≤ N₂ := CompletedBounds.counts.twoBlocks
  let xs := flats witness
  let T := fun k => fun p : List Nat => decide (blockCount p ≤ k)
  have inc : (xs.filter (T 4)) ⊆ xs.filter other := by
    intro p hp
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hp
    have k : blockCount p ≤ 4 := by simpa [T] using ok
    have sixFalse : six p=false := by simp [six,show blockCount p ≠ 6 by grind]
    have k6 : blockCount p ≤ 6 := Nat.le_trans k (by simp)
    exact List.mem_filter.mpr ⟨mem,by simp [other,sixFalse,k6]⟩
  have nd : xs.Nodup := (Lifting.distinct_codes _).filter _
  have nd4 : (xs.filter (T 4)).Nodup := nd.filter _
  have sub4 : (xs.filter (T 4)).length ≤ (xs.filter other).length :=
    List.Nodup.length_le_of_subset nd4 inc
  have N4 : number 4 ≤ N₄ := Nat.le_trans sub4 CompletedBounds.counts.others
  have splitGeneric {α : Type} (ps : List α) (t s : α → Bool) :
      (ps.filter t).length ≤ (ps.filter s).length +
        (ps.filter (fun p => t p && !(s p))).length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      cases ht : t p <;> cases hs : s p <;> simp [ht, hs] <;> grind
  have splitList : (xs.filter (T 6)).length ≤
      (xs.filter six).length + (xs.filter other).length :=
    splitGeneric xs (T 6) six
  have N6 : number 6 ≤ N₆ := Nat.le_trans splitList
    (Nat.add_le_add CompletedBounds.counts.sixCore CompletedBounds.counts.others)
  have step (a r m U : Nat) (h : budget a ≤ r) (q : number (2*(a+1)) ≤ m)
      (e : U = r + m*D + base^(a+1)*r) : budget (a+1) ≤ U := by
    rw [budget, e]
    exact Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul_right D q)) (Nat.mul_le_mul_left _ h)
  have h₁ : budget 1 ≤ R₁ :=
    step 0 1 N₂ R₁
      (by exact Nat.le_refl 1)
      N2
      (by
        simp only [R₁, Nat.zero_add, Nat.pow_one, Nat.mul_one])

  have h₂ : budget 2 ≤ R₂ :=
    step 1 R₁ N₄ R₂ h₁ N4
      (by
        simp only [R₂, Nat.reduceAdd])

  have h₃ : budget 3 ≤ R₃ :=
    step 2 R₂ N₆ R₃ h₂ N6
      (by
        simp only [R₃, Nat.reduceAdd])

  exact ⟨h₁, h₂, h₃⟩



def interval₂ := extensions 112 - errorRadius 2 - base^2*R₁
def interval₃ := upper₃ + errorRadius 3 + base^3*R₂
def interval₄ := 735*extensions 0 - errorRadius 4 - base^4*R₃

/-- All arithmetic involving the large powers is factored through this
    function. Its body is not reduced in the symbolic calculation. -/
private def pow2 (n : Nat) : Nat := 2^n

private theorem pow2_mul (a b : Nat) :
    pow2 a * pow2 b = pow2 (a+b) :=
  (Nat.pow_add 2 a b).symm

private theorem pow2_positive (n : Nat) : 0 < pow2 n :=
  Nat.pow_pos (by simp)

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b :=
  Nat.pow_le_pow_right (by simp) h

private theorem power_product {a b x y : Nat}
    (ha : a ≤ pow2 x) (hb : b ≤ pow2 y) : a*b ≤ pow2 (x+y) :=
  Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq (pow2_mul x y))

private theorem power_sum {a b x : Nat}
    (ha : a ≤ pow2 x) (hb : b ≤ pow2 x) : a+b ≤ pow2 (x+1) := by
  have h : pow2 x + pow2 x = pow2 (x+1) := by
    change (2:Nat)^x + 2^x = 2^(x+1)
    rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq h)

private theorem ext_pow (l : Nat) : extensions l = pow2 (32*(3136-l)) := rfl
private theorem D_pow : D = pow2 196 := rfl

section SmallNumerals
set_option exponentiation.threshold 1024

private theorem slots_cap : slots ≤ pow2 229 := by simp [slots, pow2]
private theorem prefactor_cap : prefactor ≤ pow2 694 := by simp [prefactor, pow2]
private theorem base_cap : base ≤ pow2 34 := by simp [base, pow2]
private theorem base2_cap : base^2 ≤ pow2 68 := by simp [base, pow2]
private theorem base3_cap : base^3 ≤ pow2 102 := by simp [base, pow2]
private theorem base4_cap : base^4 ≤ pow2 136 := by simp [base, pow2]
private theorem six_cap : (6:Nat)^32 ≤ pow2 83 := by simp [pow2]
private theorem one_cap : 1 ≤ pow2 34 := by simp [pow2]
private theorem D_sum_cap : D+D ≤ pow2 197 := by simp [D, pow2]
private theorem lead2_pos : 1 ≤ pow2 128 := by simp [pow2]
private theorem lead4_pos : 1 ≤ 735*pow2 128 := by simp [pow2]

end SmallNumerals

private theorem cast_sub_loss (T E L : Nat) (h : E+L ≤ T) :
    ((T-E-L : Nat) : Int) + (E:Int) + (L:Int) = (T:Int) := by
  have he : E ≤ T := Nat.le_trans (Nat.le_add_right _ _) h
  have hl : L ≤ T-E := by
    grind
  have e1 := Nat.sub_add_cancel he
  have e2 := Nat.sub_add_cancel hl
  have eq : T-E-L+E+L = T := by grind
  have cast := congrArg (fun n : Nat => (n:Int)) eq
  simpa only [Int.natCast_add] using cast

private theorem interval_lower (T H E L : Nat) (M Z : Int)
    (hT : T ≤ H) (hLoss : E+L ≤ T)
    (hM : Within (M-(H:Int)) E) (hZ : Within Z L) :
    ((T-E-L : Nat) : Int) ≤ M-Z := by
  have cast := cast_sub_loss T E L hLoss
  have hTH : (T:Int) ≤ (H:Int) := Int.ofNat_le.mpr hT
  simp only [Within] at hM hZ
  grind

private theorem interval_upper (T H E L : Nat) (M Z : Int)
    (hT : H ≤ T)
    (hM : Within (M-(H:Int)) E) (hZ : Within Z L) :
    Within (M-Z) (T+E+L) := by
  have hHT : (H:Int) ≤ (T:Int) := Int.ofNat_le.mpr hT
  have nonneg : 0 ≤ (H:Int) := Int.natCast_nonneg _
  simp only [Within, Int.natCast_add] at hM hZ ⊢
  grind

private theorem scaled_sub_bounds (a x e l : Nat)
    (pa : 1 ≤ a) (h : e+l ≤ x) :
    (a-1)*x ≤ a*x-e-l ∧ e+l ≤ a*x := by
  have eq : a*x = (a-1)*x+x := by
    calc
      a*x = ((a-1)+1)*x := congrArg (fun t : Nat => t*x) (Nat.sub_add_cancel pa).symm
      _ = (a-1)*x+x := by rw [Nat.add_mul, Nat.one_mul]
  have le : (a-1)*x+(e+l) ≤ a*x := by
    rw [eq]
    exact Nat.add_le_add_left h _
  constructor
  · grind
  · exact Nat.le_trans (Nat.le_add_left _ _) le

private theorem mul_scaled (a b x y : Nat) :
    (a*pow2 x)*(b*pow2 y) = (a*b)*pow2 (x+y) := by
  calc
    _ = (a*b)*(pow2 x*pow2 y) := by ac_rfl
    _ = _ := by rw [pow2_mul]

section SymbolicArithmetic

set_option exponentiation.threshold 512


attribute [local irreducible] pow2 N₂ N₄ N₆ R₁ R₂ R₃
attribute [local irreducible] errorRadius interval₂ interval₃ interval₄

-- The following bounds use only monotonicity and addition of exponents.
private theorem N2_cap : N₂ ≤ pow2 92901 := by
  rw [N₂, ext_pow]
  exact power_product slots_cap (Nat.le_refl _ : pow2 92672 ≤ pow2 92672)

private theorem N4_cap : N₄ ≤ pow2 97893 := by
  rw [N₄, ext_pow]
  exact power_product slots_cap (Nat.le_refl _ : pow2 97664 ≤ pow2 97664)

private theorem N6_cap : N₆ ≤ pow2 98516 := by
  rw [N₆, ext_pow 60, ext_pow 84]

  change (6 : Nat)^32 * pow2 98432 +
    slots * pow2 97664 ≤ pow2 98516

  have a : (6 : Nat)^32 * pow2 98432 ≤ pow2 98515 :=
    power_product six_cap
      (Nat.le_refl (pow2 98432))

  have b : slots * pow2 97664 ≤ pow2 97893 :=
    power_product slots_cap
      (Nat.le_refl (pow2 97664))

  have exponentBound : (97893 : Nat) ≤ 98515 := by
    simp

  have powerBound : pow2 97893 ≤ pow2 98515 :=
    pow2_mono (a := 97893) (b := 98515) exponentBound

  have b' : slots * pow2 97664 ≤ pow2 98515 :=
    Nat.le_trans b powerBound

  exact power_sum (x := 98515) a b'


private theorem R1_cap : R₁ ≤ pow2 93099 := by
  rw [R₁, D_pow]
  have a : N₂*pow2 196 ≤ pow2 93097 := power_product N2_cap (Nat.le_refl _)
  have b : 1 ≤ pow2 93097 := Nat.le_trans one_cap (pow2_mono (by simp))
  have c : base ≤ pow2 93098 := Nat.le_trans base_cap (pow2_mono (by simp))
  exact power_sum (power_sum b a) c

private theorem R2_cap : R₂ ≤ pow2 98091 := by
  rw [R₂, D_pow]
  have a : N₄*pow2 196 ≤ pow2 98089 := power_product N4_cap (Nat.le_refl _)
  have b : R₁ ≤ pow2 98089 := Nat.le_trans R1_cap (pow2_mono (by simp))
  have c : base^2*R₁ ≤ pow2 93167 := power_product base2_cap R1_cap
  exact power_sum (power_sum b a) (Nat.le_trans c (pow2_mono (by simp)))

private theorem R3_cap : R₃ ≤ pow2 98714 := by
  rw [R₃, D_pow]
  have a : N₆*pow2 196 ≤ pow2 98712 := power_product N6_cap (Nat.le_refl _)
  have b : R₂ ≤ pow2 98712 := Nat.le_trans R2_cap (pow2_mono (by simp))
  have c : base^3*R₂ ≤ pow2 98193 := power_product base3_cap R2_cap
  exact power_sum (power_sum b a) (Nat.le_trans c (pow2_mono (by simp)))

private theorem err2_cap : errorRadius 2 ≤ pow2 96554 := by
  rw [errorRadius, loss, ext_pow]
  change slots*pow2 96128*(D+D) ≤ pow2 96554
  exact power_product (power_product slots_cap (Nat.le_refl _ : pow2 96128 ≤ pow2 96128)) D_sum_cap

private theorem err3_cap : errorRadius 3 ≤ pow2 98090 := by
  rw [errorRadius, loss, ext_pow]
  change slots*pow2 97664*(D+D) ≤ pow2 98090
  exact power_product (power_product slots_cap (Nat.le_refl _ : pow2 97664 ≤ pow2 97664)) D_sum_cap

private theorem err4_cap : errorRadius 4 ≤ pow2 99562 := by
  rw [errorRadius, loss, ext_pow]
  change slots*pow2 99136*(D+D) ≤ pow2 99562
  exact power_product (power_product slots_cap (Nat.le_refl _ : pow2 99136 ≤ pow2 99136)) D_sum_cap

private theorem loss2_cap : errorRadius 2+base^2*R₁ ≤ pow2 96640 := by
  have b : base^2*R₁ ≤ pow2 93167 := power_product base2_cap R1_cap
  have h : errorRadius 2+base^2*R₁ ≤ pow2 96555 :=
    power_sum err2_cap (Nat.le_trans b (pow2_mono (by simp)))
  exact Nat.le_trans h (pow2_mono (by simp))

private theorem loss4_cap : errorRadius 4+base^4*R₃ ≤ pow2 100224 := by
  have b : base^4*R₃ ≤ pow2 98850 := power_product base4_cap R3_cap
  have h : errorRadius 4+base^4*R₃ ≤ pow2 99563 :=
    power_sum err4_cap (Nat.le_trans b (pow2_mono (by simp)))
  exact Nat.le_trans h (pow2_mono (by simp))

private theorem loss3_cap :
    prefactor*extensions 84 + errorRadius 3+base^3*R₂ ≤ pow2 98368 := by
  have a : prefactor*extensions 84 ≤ pow2 98358 := by
    rw [ext_pow]
    exact power_product prefactor_cap (Nat.le_refl _ : pow2 97664 ≤ pow2 97664)
  have b : base^3*R₂ ≤ pow2 98193 := power_product base3_cap R2_cap
  have c : prefactor*extensions 84+errorRadius 3 ≤ pow2 98359 :=
    power_sum a (Nat.le_trans err3_cap (pow2_mono (by simp)))
  have h : prefactor*extensions 84+errorRadius 3+base^3*R₂ ≤ pow2 98360 :=
    power_sum c (Nat.le_trans b (pow2_mono (by simp)))
  exact Nat.le_trans h (pow2_mono (by simp))

private theorem leading2 :
    extensions 112 = pow2 128 * pow2 96640 := by
  rw [ext_pow, pow2_mul]

private theorem leading4 :
    735*extensions 0 = (735*pow2 128)*pow2 100224 := by
  rw [ext_pow, Nat.mul_assoc, pow2_mul]

private theorem low2_nat :
    (pow2 128-1)*pow2 96640 ≤ interval₂ ∧
      errorRadius 2+base^2*R₁ ≤ extensions 112 := by
  rw [interval₂, leading2]
  exact scaled_sub_bounds _ _ _ _ lead2_pos loss2_cap

private theorem low4_nat :
    (735*pow2 128-1)*pow2 100224 ≤ interval₄ ∧
      errorRadius 4+base^4*R₃ ≤ 735*extensions 0 := by
  rw [interval₄, leading4]
  exact scaled_sub_bounds _ _ _ _ lead4_pos loss4_cap

private theorem high3_nat :
    interval₃ ≤ (15*6^32*pow2 64+1)*pow2 98368 := by

  rw [interval₃, upper₃, ext_pow 60]

  have eq :
      (15*6^32)*pow2 98432 =
        (15*6^32*pow2 64)*pow2 98368 := by
    calc
      (15*6^32)*pow2 98432 =
          (15*6^32)*(pow2 64*pow2 98368) :=
        congrArg
          (fun t : Nat => (15*6^32)*t)
          (pow2_mul 64 98368).symm

      _ = (15*6^32*pow2 64)*pow2 98368 :=
        (Nat.mul_assoc
          (15*6^32) (pow2 64) (pow2 98368)).symm

  rw [eq, Nat.add_mul, Nat.one_mul]

  have h :=
    Nat.add_le_add_left loss3_cap
      (15*6^32*pow2 64*pow2 98368)

  simpa only [Nat.add_assoc] using h



private theorem high2_nat : interval₂ ≤ pow2 96768 := by
  rw [interval₂, ext_pow 112]
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)

private theorem high4_nat : interval₄ ≤ 735*pow2 100352 := by
  rw [interval₄, ext_pow 0]
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)

private theorem low3_nat :
    15*6^32*pow2 98432 ≤ interval₃ := by

  have addFour (a b c d : Nat) :
      a ≤ a+b+c+d := by
    calc
      a ≤ a+b :=
        Nat.le_add_right a b

      _ ≤ a+b+c :=
        Nat.le_add_right (a+b) c

      _ ≤ a+b+c+d :=
        Nat.le_add_right (a+b+c) d

  have bound :=
    addFour
      (15*6^32*pow2 98432)
      (prefactor*pow2 97664)
      (errorRadius 3)
      (base^3*R₂)

  simpa only [
    interval₃,
    upper₃,
    ext_pow 60,
    ext_pow 84
  ] using bound


end SymbolicArithmetic

section IntervalProofs
attribute [local irreducible] interval₂ interval₃ interval₄

theorem exact_intervals :
    (interval₂ : Int) ≤ SignedKL.coeff witness 2 ∧
    Within (SignedKL.coeff witness 3) interval₃ ∧
    (interval₄ : Int) ≤ SignedKL.coeff witness 4 := by
  have split (i : Nat) (idx : i=2 ∨ i=3 ∨ i=4) :
      SignedKL.coeff witness i = SignedKL.proper SignedKL.coeff witness (witness.order-1-i)
        - SignedKL.proper SignedKL.coeff witness i := by
    have rank : 1 < witness.order := by rw [order_eq]; simp
    have low : 2*i < witness.order-1 := by
      rw [order_eq]
      rcases idx with rfl|rfl|rfl <;> simp
    exact SignedKL.low_degree _ rank _ low
  have h₂ := mirror_difference 2 (Or.inl rfl)
  have h₃ := mirror_difference 3 (Or.inr (Or.inl rfl))
  have h₄ := mirror_difference 4 (Or.inr (Or.inr rfl))
  have L₂ := widen (low_witness 2 (by simp) (by simp))
    (Nat.mul_le_mul_left (base^2) numeric_budgets.1)
  have L₃ := widen (low_witness 3 (by simp) (by simp))
    (Nat.mul_le_mul_left (base^3) numeric_budgets.2.1)
  have L₄ := widen (low_witness 4 (by simp) (by simp))
    (Nat.mul_le_mul_left (base^4) numeric_budgets.2.2)
  have mirrorIndex (i j : Nat)
      (h : witness.order - 1 - i = j) :
      FiveSums.H i = witnessZ j := by
    change witnessZ (witness.order - 1 - i) = witnessZ j
    exact congrArg witnessZ h

  have index₂ : witness.order - 1 - 2 = 100381 := by
    simp only [order_eq, Nat.reduceSub]

  have index₃ : witness.order - 1 - 3 = 100380 := by
    simp only [order_eq, Nat.reduceSub]

  have index₄ : witness.order - 1 - 4 = 100379 := by
    simp only [order_eq, Nat.reduceSub]

  have rows : extensions 112 ≤ FiveSums.H 2 := by
    rw [mirrorIndex 2 100381 index₂]
    exact CompletedBounds.five_bounds.rows

  have cubic : FiveSums.H 3 ≤ upper₃ := by
    rw [mirrorIndex 3 100380 index₃]
    exact CompletedBounds.five_bounds.highThree

  have cols : 735 * extensions 0 ≤ FiveSums.H 4 := by
    rw [mirrorIndex 4 100379 index₄]
    exact CompletedBounds.five_bounds.columns
  refine ⟨?_, ?_, ?_⟩
  · rw [split 2 (Or.inl rfl), interval₂]
    exact interval_lower _ _ _ _ _ _ rows low2_nat.2 h₂ L₂
  · rw [split 3 (Or.inr (Or.inl rfl)), interval₃]
    exact interval_upper _ _ _ _ _ _ cubic h₃ L₃
  · rw [split 4 (Or.inr (Or.inr rfl)), interval₄]
    exact interval_lower _ _ _ _ _ _ cols low4_nat.2 h₄ L₄

private theorem squared_le {c : Int} {b : Nat}
    (h : Within c b) :
    c*c ≤ (b : Int)*(b : Int) := by

  have nB : 0 ≤ (b : Int) :=
    Int.natCast_nonneg _

  by_cases nonneg : 0 ≤ c

  · exact Int.mul_le_mul h.2 h.2 nonneg nB

  · have neg : 0 ≤ -c := by
      grind

    have bnd : -c ≤ (b : Int) := by
      have lower := h.1
      grind

    have p :=
      Int.mul_le_mul_of_nonneg_right bnd neg

    have t :=
      Int.mul_le_mul_of_nonneg_left bnd nB

    have sq : (-c)*(-c) ≤ (b : Int)*(b : Int) :=
      Int.le_trans p t

    have eq : (-c)*(-c) = c*c := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

    rw [eq] at sq
    exact sq

/-- The greatest integer multiplier for which the strict inequality follows
    from the closed intervals in this proof. -/
def multiplier : Nat := 5971778438387590798335256924

section ScalarNumerals
set_option exponentiation.threshold 1024

private theorem scalar_small_lower :
    multiplier*((15*6^32*pow2 64+1)*(15*6^32*pow2 64+1)) <
      ((pow2 128-1)*(735*pow2 128-1))*pow2 128 := by
  simp [multiplier, pow2]

private theorem scalar_small_upper :
    735*pow2 256 ≤ (multiplier+1)*((15*6^32)*(15*6^32)) := by
  simp [multiplier, pow2]

end ScalarNumerals

section ScalarComparison
attribute [local irreducible] pow2

private theorem scalar_nat_lower :
    multiplier*(interval₃*interval₃) < interval₂*interval₄ := by
  let B := 15*6^32*pow2 64+1
  let A := pow2 128-1
  let C := 735*pow2 128-1
  have hi : multiplier*(interval₃*interval₃) ≤
      multiplier*((B*pow2 98368)*(B*pow2 98368)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul high3_nat high3_nat)
  have lo : (A*pow2 96640)*(C*pow2 100224) ≤ interval₂*interval₄ :=
    Nat.mul_le_mul low2_nat.1 low4_nat.1
  have mid : multiplier*((B*pow2 98368)*(B*pow2 98368)) <
      (A*pow2 96640)*(C*pow2 100224) := by
    rw [mul_scaled B B 98368 98368, mul_scaled A C 96640 100224,
      ← Nat.mul_assoc multiplier (B*B) (pow2 (98368+98368))]
    change (multiplier*(B*B))*pow2 196736 < (A*C)*pow2 196864
    have eq : pow2 196864 = pow2 128 * pow2 196736 :=
      (pow2_mul 128 196736).symm
    rw [eq, ← Nat.mul_assoc (A*C) (pow2 128) (pow2 196736)]
    exact Nat.mul_lt_mul_of_pos_right scalar_small_lower (pow2_positive _)
  exact Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le mid lo)

private theorem scalar_nat_upper :
    interval₂*interval₄ ≤ (multiplier+1)*(interval₃*interval₃) := by
  let B := 15*6^32
  have lo : interval₂*interval₄ ≤ pow2 96768*(735*pow2 100352) :=
    Nat.mul_le_mul high2_nat high4_nat
  have hi : (multiplier+1)*((B*pow2 98432)*(B*pow2 98432)) ≤
      (multiplier+1)*(interval₃*interval₃) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul low3_nat low3_nat)
  have mid : pow2 96768*(735*pow2 100352) ≤
      (multiplier+1)*((B*pow2 98432)*(B*pow2 98432)) := by
    have e : pow2 96768*(735*pow2 100352) = 735*pow2 197120 := by
      calc
        _ = 735*(pow2 96768*pow2 100352) := by ac_rfl
        _ = _ := by rw [pow2_mul]
    rw [e, mul_scaled B B 98432 98432,
      ← Nat.mul_assoc (multiplier+1) (B*B) (pow2 (98432+98432))]
    change 735*pow2 197120 ≤ ((multiplier+1)*(B*B))*pow2 196864
    have eq : pow2 197120 = pow2 256*pow2 196864 :=
      (pow2_mul 256 196864).symm
    rw [eq, ← Nat.mul_assoc 735 (pow2 256) (pow2 196864)]
    exact Nat.mul_le_mul_right _ scalar_small_upper
  exact Nat.le_trans lo (Nat.le_trans mid hi)

private theorem scalar_multiplier :
    (multiplier : Int) * ((interval₃ : Int) * (interval₃ : Int)) <
      (interval₂ : Int) * (interval₄ : Int) ∧
    (interval₂ : Int) * (interval₄ : Int) ≤
      (multiplier+1 : Int) * ((interval₃ : Int) * (interval₃ : Int)) := by
  constructor
  · have h := Int.ofNat_lt.mpr scalar_nat_lower
    simpa only [Int.natCast_mul] using h
  · have h := Int.ofNat_le.mpr scalar_nat_upper
    simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] using h

end ScalarComparison

/-- Signed recurrence gap, with every integer scale through the greatest
    scale furnished by the partition-count estimates. -/
theorem scaled_gap_of_le (m : Nat) (bound : m ≤ multiplier) :
    (m : Int) * (SignedKL.coeff witness 3 * SignedKL.coeff witness 3) <
      SignedKL.coeff witness 2 * SignedKL.coeff witness 4 := by
  obtain ⟨q,c,r⟩ := exact_intervals
  have scaled := Int.mul_le_mul_of_nonneg_left (squared_le c) (Int.natCast_nonneg m)
  have mid := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr bound)
    (Int.mul_nonneg (Int.natCast_nonneg interval₃) (Int.natCast_nonneg interval₃))
  have p := Int.mul_le_mul_of_nonneg_right q (Int.natCast_nonneg interval₄)
  have t := Int.mul_le_mul_of_nonneg_left r (Int.le_trans (Int.natCast_nonneg _) q)
  exact Int.lt_of_le_of_lt (Int.le_trans scaled mid)
    (Int.lt_of_lt_of_le scalar_multiplier.1 (Int.le_trans p t))

theorem scaled_gap :
    (5971778438387590798335256924 : Int) *
      (SignedKL.coeff witness 3 * SignedKL.coeff witness 3) <
      SignedKL.coeff witness 2 * SignedKL.coeff witness 4 :=
  scaled_gap_of_le multiplier (Nat.le_refl _)

theorem scaled_gap92 :
    (2 : Int)^92 * (SignedKL.coeff witness 3 * SignedKL.coeff witness 3) <
      SignedKL.coeff witness 2 * SignedKL.coeff witness 4 := by
  have bound : (2:Nat)^92 ≤ multiplier := by simp [multiplier]
  have h := scaled_gap_of_le (2^92) bound
  have cast : ((2^92 : Nat) : Int) = (2 : Int)^92 := by rfl
  simpa only [cast] using h

/-- Failure of log concavity for the signed palindromic coefficients. -/
theorem coefficient_gap :
    SignedKL.coeff witness 3 * SignedKL.coeff witness 3 <
      SignedKL.coeff witness 2 * SignedKL.coeff witness 4 := by
  have bound : 1 ≤ multiplier := by simp [multiplier]
  simpa only [Int.natCast_one, Int.one_mul] using scaled_gap_of_le 1 bound

end IntervalProofs

end SignedGapProofs

end GraphicKL.SignedGap
