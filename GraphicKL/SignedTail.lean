import GraphicKL.TailBound
import GraphicKL.SignedGap

namespace GraphicKL.SignedTail
open PartitionSums FlatSupport ColumnCharges SignedGap Palindromic

section SignedTailProofs
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private abbrev A : Nat := 2^34
private abbrev B : Nat := 2^52

private theorem power_le {a b : Nat} (h : a ≤ b) :
    (2:Nat)^a ≤ (2:Nat)^b :=
  Nat.pow_le_pow_right (by simp) h

private theorem power_product_le (a b c : Nat) (h : a+b ≤ c) :
    (2:Nat)^a * 2^b ≤ 2^c :=
  Nat.le_trans (Nat.le_of_eq (Nat.pow_add 2 a b).symm) (power_le h)

private theorem rank_count_cap {n : Nat} (h : n ≤ 100384) :
    1+n*n ≤ A :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul h h) 1) (by simp [A])

private theorem order_cap {n : Nat} (h : n ≤ 100384) :
    n ≤ (2:Nat)^17 :=
  Nat.le_trans h (by simp)

private theorem add_within {u v : Int} {r s : Nat}
    (h : Within u r) (k : Within v s) :
    Within (u+v) (r+s) := by
  simp only [Within, Int.natCast_add] at h k ⊢
  grind

private theorem sum_within {α : Type} (xs : List α)
    (f : α → Int) (b : α → Nat)
    (hf : ∀ x ∈ xs, Within (f x) (b x)) :
    Within ((xs.map f).sum) (mass b xs) := by
  induction xs with
  | nil => exact SignedGap.zero 0
  | cons x xs ih =>
    have head := hf x (by simp)
    have tail := ih (fun y hy => hf y (by simp [hy]))
    change Within (f x+(xs.map f).sum) (b x+mass b xs)
    exact add_within head tail

/-- Sum the absolute majorants separately at each possible quotient order.
Every proper flat drops at least one rank. -/
private theorem buckets (g : Graph) (cap : g.order ≤ 100384)
    (f : List Nat → Int) (b : Nat → Nat) (K : Nat)
    (point : ∀ p ∈ flats g, Within (f p) (b (blockCount p)))
    (atRank : ∀ k < g.order, A^(g.order-k)*b k ≤ K) :
    Within (((flats g).map f).sum) (g.order*K) := by
  apply widen (sum_within _ _ _ point)
  let bucket := fun k (p : List Nat) => if blockCount p=k then b k else 0
  have splitSum : mass (fun p => b (blockCount p)) (flats g) =
      mass (fun k => mass (bucket k) (flats g)) (List.range g.order) := by
    rw [swapMass]
    apply mass_congr
    intro p hp
    have one := oneHot (bs := List.range g.order) List.nodup_range
      (blockCount p) (b (blockCount p))
    rw [ite_eq_left (List.mem_range.mpr (proper_order hp))] at one
    apply Eq.trans one.symm
    apply mass_congr
    intro k _
    by_cases h : blockCount p=k <;> simp [bucket,h]
  rw [splitSum]
  have each (k : Nat) (hk : k ∈ List.range g.order) :
      mass (bucket k) (flats g) ≤ K := by
    have lt := List.mem_range.mp hk
    let test := fun p : List Nat => decide (blockCount p=k)
    have eq : mass (bucket k) (flats g) =
        mass (fun _ => b k) ((flats g).filter test) := by
      simpa [bucket,test] using
        TailBound.filter_sum (flats g) test (fun _ => b k)
    rw [eq]
    have count : ((flats g).filter test).length ≤ A^(g.order-k) :=
      Nat.le_trans (TailBound.one_per_rank g k (Nat.le_of_lt lt))
        (Nat.pow_le_pow_left (rank_count_cap cap) (g.order-k))
    have summed : mass (fun _ => b k) ((flats g).filter test) ≤
        ((flats g).filter test).length*b k :=
      mass_le (fun _ _ => Nat.le_refl _)
    exact Nat.le_trans summed
      (Nat.le_trans (Nat.mul_le_mul_right (b k) count) (atRank k lt))
  have total := mass_le (xs := List.range g.order) (b := K) each
  simpa only [List.length_range] using total

/-- The two sums are absorbed by an extra eighteen binary powers. -/
private theorem exponent_budget (n E : Nat) (hn : n ≤ (2:Nat)^17)
    (he : 18 ≤ E) :
    n*2^(E-18)+n*2^(E-18) ≤ (2:Nat)^E := by
  let F := (2:Nat)^(E-18)
  change n*F+n*F ≤ (2:Nat)^E
  have le : n*F ≤ (2:Nat)^17*F := Nat.mul_le_mul_right F hn
  have twice : (2:Nat)^17+2^17 = 2^18 := by rfl
  have idx : 18+(E-18) = E := by grind
  calc
    n*F+n*F ≤ (2:Nat)^17*F+2^17*F := Nat.add_le_add le le
    _ = ((2:Nat)^17+2^17)*F := (Nat.add_mul _ _ _).symm
    _ = (2:Nat)^18*F := congrArg (fun t : Nat => t*F) twice
    _ = (2:Nat)^(18+(E-18)) := (Nat.pow_add 2 18 (E-18)).symm
    _ = (2:Nat)^E := congrArg (fun t : Nat => (2:Nat)^t) idx

private theorem quotient_exponent (n k : Nat) (hk : k < n) :
    34*(n-k)+52*k ≤ 52*n-18 := by
  have split : n-k+k = n := Nat.sub_add_cancel (Nat.le_of_lt hk)
  have drop : 1 ≤ n-k := by grind
  grind

private theorem quotient_power (n k : Nat) (hk : k < n) :
    A^(n-k)*B^k ≤ 2^(52*n-18) := by
  change ((2:Nat)^34)^(n-k)*((2:Nat)^52)^k ≤ 2^(52*n-18)
  rw [← Nat.pow_mul 2 34 (n-k), ← Nat.pow_mul 2 52 k]
  exact power_product_le (34*(n-k)) (52*k) (52*n-18)
    (quotient_exponent n k hk)

private theorem base_case (g : Graph) (i r : Nat)
    (h : g.order ≤ 1) (hr : 0 < r) :
    Within (SignedKL.coeff g i) r := by
  rw [SignedKL.rank_zero g h i]
  by_cases z : i=0
  · rw [ite_eq_left z]
    change -(r:Int) ≤ 1 ∧ (1:Int) ≤ (r:Int)
    grind
  · rw [ite_eq_right z]
    exact SignedGap.zero r

/-- A two-sided quotient bound for the integer recurrence. The factor
2^18 pays for two signed sums and fewer than 2^17 possible quotient ranks. -/
theorem quotient (g : Graph) (i : Nat) (cap : g.order ≤ 100384) :
    Within (SignedKL.coeff g i) (B^g.order) := by
  suffices all : ∀ n, ∀ g : Graph, g.order ≤ n → g.order ≤ 100384 →
      ∀ i, Within (SignedKL.coeff g i) (B^g.order) from
    all g.order g (Nat.le_refl _) cap i
  intro n
  induction n with
  | zero =>
    intro x hx _ j
    have tiny : x.order ≤ 1 := Nat.le_trans hx (by simp)
    exact base_case x j _ tiny (Nat.pow_pos (by simp))
  | succ n ih =>
    intro x hx small j
    by_cases tiny : x.order ≤ 1
    · exact base_case x j _ tiny (Nat.pow_pos (by simp))
    have rank : 1 < x.order := Nat.lt_of_not_ge tiny
    by_cases high : x.order-1 ≤ 2*j
    · rw [SignedKL.high_degree x rank j high]
      exact SignedGap.zero _
    have low : 2*j < x.order-1 := Nat.lt_of_not_ge high
    let K := (2:Nat)^(52*x.order-18)
    have each (d : Nat) :
        Within (SignedKL.proper SignedKL.coeff x d) (x.order*K) := by
      change Within (((flats x).map (val x d)).sum) (x.order*K)
      apply buckets x small (val x d) (fun k => B^k)
      · intro p hp
        have drop := proper_order hp
        have qn : (GraphicKL.quotient x p).order ≤ n :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le drop hx)
        have qs : (GraphicKL.quotient x p).order ≤ 100384 :=
          Nat.le_trans (Nat.le_of_lt drop) small
        by_cases inside : x.order-blockCount p ≤ d
        · rw [val, ite_eq_left inside]
          exact ih (GraphicKL.quotient x p) qn qs _
        · rw [val, ite_eq_right inside]
          exact SignedGap.zero _
      · intro k hk
        exact quotient_power x.order k hk
    rw [SignedKL.low_degree x rank j low]
    apply widen (SignedGap.sub (each (x.order-1-j)) (each j))
    have eBound : 18 ≤ 52*x.order := by grind
    have h : x.order*K+x.order*K ≤ (2:Nat)^(52*x.order) :=
      exponent_budget x.order (52*x.order) (order_cap small) eBound
    exact Nat.le_trans h (Nat.le_of_eq (Nat.pow_mul 2 52 x.order))

def labels (i : Nat) := (max 1 (2*i))^32
def envelope (i : Nat) := labels i * 2^(100352+140*i)
private def halfBudget (i : Nat) := labels i * 2^(100351+140*i)

private theorem labels_mono {a b : Nat} (h : a ≤ b) :
    labels a ≤ labels b := by
  have two : 2*a ≤ 2*b := Nat.mul_le_mul_left 2 h
  have cap : max 1 (2*a) ≤ max 1 (2*b) := by
    by_cases ha : 1 ≤ 2*a
    · rw [Nat.max_eq_right ha, Nat.max_eq_right (Nat.le_trans ha two)]
      exact two
    · rw [Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge ha))]
      exact Nat.le_max_left _ _
  exact Nat.pow_le_pow_left cap 32

private theorem labels_pos (i : Nat) : 0 < labels i := by
  have h : 1 ≤ max 1 (2*i) := Nat.le_max_left 1 (2*i)
  exact Nat.pow_pos h

private theorem envelope_pos (i : Nat) : 0 < envelope i :=
  Nat.mul_pos (labels_pos i) (Nat.pow_pos (by simp))

/-- Keep the crossing exponent variable throughout the calculation. -/
private theorem high_arithmetic (i cut : Nat) (pos : 0 < i) :
    (2*i)^32*100353^(2*i)*2^cut*B^(2*i) ≤
      labels i*2^(cut+138*i) := by
  have page : 100353 ≤ (2:Nat)^17 := by simp
  have m := Nat.pow_le_pow_left page (2*i)
  have h : (2*i)^32*100353^(2*i)*2^cut*B^(2*i) ≤
      (2*i)^32*((2:Nat)^17)^(2*i)*2^cut*B^(2*i) :=
    Nat.mul_le_mul_right (B^(2*i))
      (Nat.mul_le_mul_right (2^cut) (Nat.mul_le_mul_left ((2*i)^32) m))
  have l : labels i = (2*i)^32 := by
    have p : 1 ≤ 2*i := by grind
    simp only [labels, Nat.max_eq_right p]
  have factor : ((2:Nat)^17)^(2*i)*2^cut*B^(2*i) =
      2^(cut+138*i) := by
    change ((2:Nat)^17)^(2*i)*2^cut*((2:Nat)^52)^(2*i) = 2^(cut+138*i)
    rw [← Nat.pow_mul 2 17 (2*i), ← Nat.pow_mul 2 52 (2*i)]
    rw [← Nat.pow_add 2 (17*(2*i)) cut,
      ← Nat.pow_add 2 (17*(2*i)+cut) (52*(2*i))]
    have idx : 17*(2*i)+cut+52*(2*i) = cut+138*i := by grind
    exact congrArg (fun n : Nat => (2:Nat)^n) idx
  calc
    _ ≤ (2*i)^32*((2:Nat)^17)^(2*i)*2^cut*B^(2*i) := h
    _ = labels i*(((2:Nat)^17)^(2*i)*2^cut*B^(2*i)) := by
      rw [l] <;> ac_rfl
    _ = labels i*2^(cut+138*i) :=
      congrArg (fun n : Nat => labels i*n) factor

private theorem high {g : Graph} (hg : Below witness g) (i : Nat)
    (pos : 0<i) (hi : i < g.order-1) :
    Within (SignedKL.proper SignedKL.coeff g (g.order-1-i)) (halfBudget i) := by
  let test := fun p : List Nat => decide (blockCount p≤2*i)
  have sz := (descendants hg).2.1
  rw [order_eq] at sz
  have total := massWithin (flats g) (val g (g.order-1-i)) test (B^(2*i)) (by
    intro p hp
    have n := proper_order hp
    rw [mirror_val i pos hi hp]
    by_cases ok : blockCount p ≤ 2*i
    · simp only [test,decide_eq_true_eq,ite_eq_left ok]
      by_cases l : i+1 ≤ blockCount p
      · rw [ite_eq_left ⟨l,ok⟩]
        have qs : (GraphicKL.quotient g p).order ≤ 100384 :=
          Nat.le_trans (Nat.le_of_lt n) sz
        exact widen (quotient (GraphicKL.quotient g p) _ qs)
          (Nat.pow_le_pow_right (by simp) ok)
      · rw [ite_eq_right (fun h => l h.1)]
        exact SignedGap.zero _
    · simp [test,ok])
  have aux (cut : Nat) (hc : 100352 ≤ cut) :
      ((flats g).filter test).length*B^(2*i) ≤ labels i*2^(cut+138*i) := by
    have bounds : ∀ p ∈ flats witness, test p = true →
        blockCount p ≤ 2*i ∧
        (blockCount p ≤ 2*i ∨ FiveSums.covered p = true) ∧
        PageExtensions.weightedCrossings (Encoding.read (Encoding.coreCode p))
          corePairs ≤ cut := by
      intro p hp yes
      have small : blockCount p ≤ 2*i := by simpa [test] using yes
      have sum := CoreCuts.complementary (Encoding.read (Encoding.coreCode p)) corePairs
      rw [construction_numbers.2] at sum
      have cross : PageExtensions.weightedCrossings
          (Encoding.read (Encoding.coreCode p)) corePairs ≤ 100352 := by grind
      exact ⟨small,Or.inl small,Nat.le_trans cross hc⟩
    have count : FiveSums.howMany test ≤ (2*i)^32*100353^(2*i)*2^cut :=
      Encoding.count test (2*i) (2*i) cut bounds
    have descent : ((flats g).filter test).length ≤ FiveSums.howMany test :=
      (descendants hg).2.2 (2*i)
    have c := Nat.le_trans descent count
    exact Nat.le_trans (Nat.mul_le_mul_right (B^(2*i)) c)
      (high_arithmetic i cut pos)
  have h := aux 100352 (Nat.le_refl 100352)
  have exp : 100352+138*i ≤ 100351+140*i := by grind
  change Within (((flats g).map (val g (g.order-1-i))).sum) (halfBudget i)
  exact widen total (Nat.le_trans h (Nat.mul_le_mul_left (labels i) (power_le exp)))

private theorem low_exponent (i d : Nat) (pos : 0 < d) (hd : d ≤ i) :
    34*d+(100352+140*(i-d)) ≤ 100334+140*i := by
  have split : i-d+d = i := Nat.sub_add_cancel hd
  grind

private theorem low_power (i d : Nat) (pos : 0 < d) (hd : d ≤ i) :
    A^d*envelope (i-d) ≤ labels i*2^(100334+140*i) := by
  have hl : labels (i-d) ≤ labels i := labels_mono (Nat.sub_le _ _)
  have hp : A^d*2^(100352+140*(i-d)) ≤ (2:Nat)^(100334+140*i) := by
    change ((2:Nat)^34)^d*2^(100352+140*(i-d)) ≤ 2^(100334+140*i)
    rw [← Nat.pow_mul 2 34 d]
    exact power_product_le _ _ _ (low_exponent i d pos hd)
  calc
    A^d*envelope (i-d) =
        labels (i-d)*(A^d*2^(100352+140*(i-d))) := by
      rw [envelope] <;> ac_rfl
    _ ≤ labels i*2^(100334+140*i) := Nat.mul_le_mul hl hp

private theorem low_radius_finish (n i : Nat) (cap : n ≤ 100384) :
    n*(labels i*2^(100334+140*i)) ≤ halfBudget i := by
  calc
    _ ≤ (2:Nat)^17*(labels i*2^(100334+140*i)) :=
      Nat.mul_le_mul_right _ (order_cap cap)
    _ = labels i*((2:Nat)^17*2^(100334+140*i)) := by ac_rfl
    _ = labels i*2^(17+(100334+140*i)) :=
      congrArg (fun n : Nat => labels i*n) (Nat.pow_add 2 17 (100334+140*i)).symm
    _ = halfBudget i := by
      have idx : 17+(100334+140*i) = 100351+140*i := by grind
      change labels i*2^(17+(100334+140*i)) = labels i*2^(100351+140*i)
      exact congrArg (fun n : Nat => labels i*(2:Nat)^n) idx

private theorem low {g : Graph} (hg : Below witness g) (i : Nat)
    (prev : ∀ p ∈ flats g, ∀ j < i,
      Within (SignedKL.coeff (GraphicKL.quotient g p) j) (envelope j)) :
    Within (SignedKL.proper SignedKL.coeff g i) (halfBudget i) := by
  let b := fun k => if g.order-k ≤ i then envelope (i-(g.order-k)) else 0
  let K := labels i * 2^(100334+140*i)
  have sz := (descendants hg).2.1
  rw [order_eq] at sz
  change Within (((flats g).map (val g i)).sum) (halfBudget i)
  refine widen (buckets g sz (val g i) b K ?_ ?_) (low_radius_finish g.order i sz)
  · intro p hp
    have drop := proper_order hp
    by_cases h : g.order-blockCount p ≤ i
    · have jlt : i-(g.order-blockCount p) < i := by grind
      simpa only [val,b,ite_eq_left h] using prev p hp (i-(g.order-blockCount p)) jlt
    · simp only [val,b,ite_eq_right h]
      exact SignedGap.zero _
  · intro k lt
    change A^(g.order-k)*(if g.order-k ≤ i then envelope (i-(g.order-k)) else 0) ≤ K
    by_cases d : g.order-k ≤ i
    · rw [ite_eq_left d]
      have dp : 0 < g.order-k := by grind
      exact low_power i (g.order-k) dp d
    · rw [ite_eq_right d, Nat.mul_zero]
      exact Nat.zero_le _

private theorem half_double (i : Nat) :
    halfBudget i+halfBudget i = envelope i := by
  let e := 100351+140*i
  have idx : 100352+140*i = e+1 := by dsimp only [e]; grind
  change labels i*(2:Nat)^e+labels i*2^e = labels i*2^(100352+140*i)
  have double : (2:Nat)^e+2^e = 2^(e+1) := by
    rw [Nat.pow_succ 2 e, Nat.mul_two]
  calc
    _ = labels i*(2^e+2^e) := (Nat.mul_add _ _ _).symm
    _ = labels i*2^(e+1) := congrArg (fun n : Nat => labels i*n) double
    _ = _ := congrArg (fun n : Nat => labels i*(2:Nat)^n) idx.symm

theorem descendant {g : Graph} (hg : Below witness g) (i : Nat) :
    Within (SignedKL.coeff g i) (envelope i) := by
  let P := fun j => ∀ (x : Graph), Below witness x →
    Within (SignedKL.coeff x j) (envelope j)
  suffices h : P i from h g hg
  apply Nat.strongRecOn (motive := P) i
  intro j ih x hx
  by_cases z : j=0
  · subst j
    exact widen (SignedClique.constant x) (envelope_pos 0)
  by_cases tiny : x.order ≤ 1
  · rw [SignedKL.rank_zero x tiny j,ite_eq_right z]
    exact SignedGap.zero _
  have rank : 1 < x.order := Nat.lt_of_not_ge tiny
  by_cases big : x.order-1 ≤ 2*j
  · rw [SignedKL.high_degree x rank j big]
    exact SignedGap.zero _
  have small : 2*j < x.order-1 := Nat.lt_of_not_ge big
  have pos : 0 < j := Nat.pos_of_ne_zero z
  have hi : j < x.order-1 := by grind
  rw [SignedKL.low_degree x rank j small]
  exact widen (SignedGap.sub (high hx j pos hi)
    (low hx j (fun p hp t ht => ih t ht _ (.contract hx hp))))
    (Nat.le_of_eq (half_double j))

theorem raw (i : Nat) (lo : 5 ≤ i) (hi : i ≤ 50191) :
    Within (SignedKL.coeff witness i) (2^(92446+1792*i)) := by
  apply widen (descendant .top i)
  let e := if i=5 then 4 else 17
  have small : max 1 (2*i) ≤ (2:Nat)^e := by
    have p : 1 ≤ 2*i := by grind
    rw [Nat.max_eq_right p]
    by_cases h : i=5 <;> simp [e,h] <;> grind
  have lab : labels i ≤ ((2:Nat)^e)^32 :=
    Nat.pow_le_pow_left small 32
  have idx : e*32+(100352+140*i) ≤ 92446+1792*i := by
    by_cases h : i=5 <;> simp [e,h] <;> grind
  calc
    envelope i ≤ ((2:Nat)^e)^32*2^(100352+140*i) :=
      Nat.mul_le_mul_right _ lab
    _ = (2:Nat)^(e*32+(100352+140*i)) := by
      rw [← Nat.pow_mul 2 e 32, ← Nat.pow_add 2 (e*32) (100352+140*i)]
    _ ≤ (2:Nat)^(92446+1792*i) := power_le idx

end SignedTailProofs

end GraphicKL.SignedTail
