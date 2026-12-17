import GraphicKL.CoreCuts

namespace GraphicKL.Encoding
open PartitionSums CompleteQuotients PageExtensions FlatSupport FiveSums

def read (p : List Nat) (i : Nat) : Nat := p[i]?.getD 0
private def sample (n : Nat) (f : Nat → Nat) := (List.range n).map f

private theorem at_sample (n : Nat) (f : Nat → Nat) {i : Nat} (h : i < n) :
    read (sample n f) i = f i := by simp [read,sample,h]

private def words (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (words k n).flatMap fun s => (List.range k).map fun a => s++[a]

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simpa [Nat.add_mul, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add head tail

private theorem words_bound (k n : Nat) : (words k n).length ≤ k^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    apply Nat.le_trans (flat_length _ _ k (fun _ _ => by simp))
    simpa [Nat.pow_succ] using Nat.mul_le_mul_right k ih

private theorem sample_mem (k n : Nat) (f : Nat → Nat) (h : ∀ i < n, f i < k) :
    sample n f ∈ words k n := by
  induction n with
  | zero => simp [words,sample]
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨sample n f,ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))),?_⟩
    exact List.mem_map.mpr ⟨f n,List.mem_range.mpr (h n (Nat.lt_succ_self n)),by
      simp [sample,List.range_succ]⟩

private def firstMark (m : List Nat) (key : Nat) : List Nat → Option Nat
  | [] => none
  | b::bs => if read m b = key then some b else firstMark m key bs

private theorem firstMark_spec (m : List Nat) (key : Nat) (bs : List Nat) :
    match firstMark m key bs with
    | some b => b ∈ bs ∧ read m b = key
    | none => ∀ b ∈ bs, read m b ≠ key := by
  induction bs with
  | nil => simp [firstMark]
  | cons b bs ih =>
    by_cases eq : read m b = key
    · simp [firstMark,eq]
    · simp only [firstMark,ite_eq_right eq]
      cases e : firstMark m key bs <;> simp [e] at ih ⊢ <;> grind

/-- Every entry designates a page by its offset plus one, with zero for
    an unused slot. A positive entry always belongs to the indicated block. -/
private def mark (p : List Nat) (b : Nat) :=
  ((members p b).head?.getD 0) - 31

private theorem mark_info (p : List Nat) (b : Nat) :
    mark p b = 0 ∨ 31+mark p b ∈ members p b := by
  cases e : members p b with
  | nil => simp [mark,e]
  | cons u vs =>
    by_cases h : u ≤ 31
    · exact Or.inl (by simp [mark, e, Nat.sub_eq_zero_of_le h])
    · have sum := Nat.add_sub_of_le (Nat.le_of_lt (Nat.not_le.mp h))
      exact Or.inr (by simpa only [mark, e, List.head?_cons, Option.getD_some, sum] using
        (show u ∈ u :: vs from by simp))

private theorem singleton_mark {p : List Nat} {b i : Nat} (hit : 32+i ∈ members p b)
    (only : ∀ u ∈ members p b, u = 32+i) : mark p b = i+1 := by
  cases e : members p b with
  | nil => simp [e] at hit
  | cons u vs =>
    have eq := only u (by simp [e])
    have shift : 32 + i = 31 + (i + 1) := by
      change (31 + 1) + i = 31 + (i + 1)
      ac_rfl
    simp only [mark, e, List.head?_cons, Option.getD_some, eq, shift, Nat.add_sub_cancel_left]

/-- Override an endpoint assignment at any page selected by the roster. -/
private def patch (m xs : List Nat) :=
  sample xs.length fun i => (firstMark m (i+1) (List.range m.length)).getD (read xs i)

private theorem assignment_exists (f : Nat → Nat) (es : List Edge) (value : Nat → Nat)
    (ok : ∀ i (hi : i < es.length), value i = f es[i].1 ∨ value i = f es[i].2) :
    ∃ xs ∈ assignments f es, xs.length = es.length ∧ ∀ i < es.length, read xs i = value i := by
  induction es generalizing value with
  | nil => exact ⟨[],by simp [assignments],rfl,by simp⟩
  | cons e es ih =>
    obtain ⟨xs,hx,len,atxs⟩ := ih (fun i => value (i+1))
      (fun i hi => by
        have hi' : i + 1 < (e :: es).length := Nat.succ_lt_succ hi
        have selected := ok (i + 1) hi'
        change value (i + 1) = f es[i].1 ∨ value (i + 1) = f es[i].2 at selected
        exact selected)
    have head := ok 0 (by simp)
    have opt : value 0 ∈ options f e := by
      by_cases eq : f e.1 = f e.2 <;> simp [options,eq] at head ⊢ <;> grind
    refine ⟨value 0::xs,List.mem_flatMap.mpr ⟨value 0,opt,List.mem_map.mpr ⟨xs,hx,rfl⟩⟩,
      by simp [len],?_⟩
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact atxs i (by simpa using hi)

private def pages := pageEdges corePairs
private abbrev numberPages := 100352
private theorem len_pages : pages.length = numberPages :=
  (LeadingFlats.page_length corePairs).trans construction_numbers.2

private def catalogue (cores : List (List Nat)) (t cut : Nat) :=
  cores.flatMap fun core =>
    if weightedCrossings (read core) corePairs ≤ cut then
      (words (numberPages+1) t).flatMap fun m =>
        (assignments (read core) pages).map fun xs => core ++ patch m xs
    else []

private theorem catalogue_bound (cores : List (List Nat)) (t cut : Nat) :
    (catalogue cores t cut).length ≤ cores.length * (numberPages+1)^t * 2^cut := by
  delta catalogue
  apply Nat.le_trans (flat_length _ _ ((numberPages+1)^t * 2^cut) ?_)
  · simp [Nat.mul_assoc]
  · intro core _
    split
    next budget =>
      have small : (assignments (read core) pages).length ≤ 2^cut := by
        rw [assignments_length,show crossings (read core) pages =
          weightedCrossings (read core) corePairs from compressed_crossings _ _]
        exact Nat.pow_le_pow_right (by simp) budget
      apply Nat.le_trans (flat_length _ _ (2^cut) (fun _ _ => by simpa using small))
      exact Nat.mul_le_mul_right _ (words_bound _ _)
    next _ => simp

def coreCode (p : List Nat) := sample 32 (read p)

theorem core_read (p : List Nat) {i : Nat} (h : i < 32) :
    read (coreCode p) i = read p i := at_sample _ _ h

theorem own {p : List Nat} (hp : p ∈ flats witness) (v : Nat) (hv : v < witness.order) :
    read p v < blockCount p ∧ v ∈ members p (read p v) := by
  have len := (valid _ p (List.mem_filter.mp hp).1).1
  have vp : v < p.length := by rw [len]; exact hv
  have e : p[v]? = some (read p v) := by simp [read,vp]
  exact ⟨(ComposeFlats.count_le p _).mp (Nat.le_refl _) _ (List.mem_of_getElem? e),
    mem_members.mpr ⟨vp,e⟩⟩

private theorem eq_read {p : List Nat} {u b : Nat} (m : u ∈ members p b) : read p u = b := by
  simp [read,(mem_members.mp m).2]

private theorem core_vertex {u : Nat} (hu : u < 32) : u < witness.order :=
  Nat.lt_trans hu (by rw [order_eq] <;> simp)

section

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

attribute [local irreducible] witness partitions corePairs pageEdges assignments

private theorem fit {p : List Nat} (hp : p ∈ flats witness) (cores : List (List Nat)) (t cut : Nat)
    (coreOK : coreCode p ∈ cores) (slots : blockCount p ≤ t ∨ covered p = true)
    (cross : weightedCrossings (read (coreCode p)) corePairs ≤ cut) :
    p ∈ catalogue cores t cut := by
  let core := coreCode p
  let f := read core
  let m := sample t (mark p)
  have len : p.length = witness.order := (valid _ p (List.mem_filter.mp hp).1).1
  have order : 32 + numberPages = witness.order := order_eq.symm
  have ml : m.length = t := by simp [m, sample]
  have cl : core.length = 32 := by simp [core, coreCode, sample]
  have coreVal {u : Nat} (hu : u < 32) : f u = read p u := at_sample _ _ hu
  have mOK : m ∈ words (numberPages + 1) t := sample_mem _ _ _ (by
    intro b _
    rcases mark_info p b with zero | atPage
    · simp [zero]
    · have hit := (mem_members.mp atPage).1
      rw [len, ← order] at hit
      have hit' : 31 + mark p b < 31 + (numberPages + 1) := hit
      exact Nat.lt_of_add_lt_add_left hit')
  let value := fun i : Nat =>
    let e := (pages[i]?).getD (0, 0)
    if read p (32+i) = f e.2 then f e.2 else f e.1
  have valOK (i : Nat) (hi : i < pages.length) :
      value i = f pages[i].1 ∨ value i = f pages[i].2 := by
    simp only [value, List.getElem?_eq_getElem hi, Option.getD_some]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨xs, hxs, lenxs, xat⟩ := assignment_exists f pages value valOK
  have patchLen : (patch m xs).length = xs.length := by simp [patch, sample]
  have fitWord : core ++ patch m xs = p := by
    apply List.ext_getElem
    · rw [List.length_append, cl, patchLen, lenxs, len_pages, len, order]
    · intro v hv vp
      have original : p[v] = read p v := by
        simp only [read, List.getElem?_eq_getElem vp, Option.getD_some]
      have hvOrder : v < witness.order := len ▸ vp
      by_cases vc : v < 32
      · have cv : v < core.length := cl.symm ▸ vc
        have fromCore : core[v] = read core v := by
          simp only [read, List.getElem?_eq_getElem cv, Option.getD_some]
        rw [List.getElem_append_left cv, original]
        exact fromCore.trans (coreVal vc)
      · have vge : 32 ≤ v := Nat.not_lt.mp vc
        let i := v - 32
        have vi : 32 + i = v := Nat.add_sub_of_le vge
        have sumBound : 32 + i < 32 + pages.length := by
          rw [vi, len_pages, order]
          exact hvOrder
        have bound : i < pages.length := Nat.lt_of_add_lt_add_left sumBound
        have xi : i < xs.length := lenxs.symm ▸ bound
        have eqLookup : (core ++ patch m xs)[v]? = some (read (patch m xs) i) := by
          have pi : i < (patch m xs).length := patchLen.symm ▸ xi
          have ge : core.length ≤ v := cl.symm ▸ vge
          rw [List.getElem?_append_right ge, cl]
          change (patch m xs)[i]? = some (read (patch m xs) i)
          simp only [read, List.getElem?_eq_getElem pi, Option.getD_some]
        suffices restored : read (patch m xs) i = read p v by
          rw [restored, List.getElem?_eq_getElem hv] at eqLookup
          exact (Option.some.inj eqLookup).trans original.symm
        rw [show read (patch m xs) i =
          (firstMark m (i+1) (List.range m.length)).getD (read xs i) from at_sample _ _ xi]
        have spec := firstMark_spec m (i+1) (List.range m.length)
        cases matchMark : firstMark m (i+1) (List.range m.length) with
        | some b =>
          simp only [matchMark] at spec
          have bt : b < t := by rw [← ml]; exact List.mem_range.mp spec.1
          have entry : read m b = mark p b := at_sample t (mark p) bt
          have em : mark p b = i+1 := entry.symm.trans spec.2
          rcases mark_info p b with zero | atPage
          · exact False.elim (Nat.succ_ne_zero i (em.symm.trans zero))
          · have address : 31 + mark p b = v := by
              rw [em, ← vi]
              calc
                31 + (i + 1) = (31 + 1) + i := by ac_rfl
                _ = 32 + i := rfl
            have vb : v ∈ members p b := address ▸ atPage
            exact (eq_read vb).symm
        | none =>
          simp only [matchMark] at spec
          rw [Option.getD_none, xat i bound]
          let b := read p v
          obtain ⟨hb, inB⟩ := own hp v hvOrder
          obtain ⟨a,c,ac,cb,ends,choices⟩ :=
            Vertices.flat_page_choices hp (v := v) (label := b) vge hvOrder hb inB
          have idx : pages[i]? = some (a,c) :=
            (LeadingFlats.decode_index corePairs i).symm.trans ends
          have either : f a = b ∨ f c = b := by
            rcases choices with left | right | single
            · exact Or.inl ((coreVal (Nat.lt_trans ac cb)).trans (eq_read left))
            · exact Or.inr ((coreVal cb).trans (eq_read right))
            · exfalso
              rcases slots with hasSlots | covered'
              · have bt : b < t := Nat.lt_of_lt_of_le hb hasSlots
                have hit : 32+i ∈ members p b := by rw [vi]; exact inB
                have unique : ∀ u ∈ members p b, u = 32+i :=
                  fun u hu => (single u hu).trans vi.symm
                have marked : mark p b = i+1 := singleton_mark (b := b) (i := i) hit unique
                have lookup : read m b = mark p b := at_sample t (mark p) bt
                have bm : b < m.length := ml.symm ▸ bt
                exact spec b (List.mem_range.mpr bm) (lookup.trans marked)
              · have hit := List.all_eq_true.mp covered' b (List.mem_range.mpr hb)
                obtain ⟨u, hu, found⟩ := List.any_eq_true.mp hit
                have coreU := List.mem_range.mp hu
                have inLength : u < p.length := len.symm ▸ core_vertex coreU
                have belongs : u ∈ members p b :=
                  mem_members.mpr ⟨inLength, by simpa using found⟩
                exact (Nat.not_lt.mpr vge) (single u belongs ▸ coreU)
          change value i = b
          simp only [value, idx, Option.getD_some, vi]
          change (if b = f c then f c else f a) = b
          by_cases same : b = f c
          · rw [ite_eq_left same]
            exact same.symm
          · rw [ite_eq_right same]
            exact either.elim id (fun hc => False.elim (same hc.symm))
  delta catalogue
  exact List.mem_flatMap.mpr ⟨core, coreOK, by
    rw [ite_eq_left cross]
    exact List.mem_flatMap.mpr ⟨m, mOK, List.mem_map.mpr ⟨xs, hxs, fitWord⟩⟩⟩

theorem count_on (cores : List (List Nat)) (q : List Nat → Bool) (t cut : Nat)
    (class_bounds : ∀ p ∈ flats witness, q p = true →
      coreCode p ∈ cores ∧ (blockCount p ≤ t ∨ covered p = true) ∧
      weightedCrossings (read (coreCode p)) corePairs ≤ cut) :
    howMany q ≤ cores.length*(numberPages+1)^t*2^cut := by
  have nd : ((flats witness).filter q).Nodup := by
    simp only [FlatSupport.flats]
    exact ((Lifting.distinct_codes witness.order).filter _).filter q
  have lengthBound : ((flats witness).filter q).length ≤ (catalogue cores t cut).length :=
    List.Nodup.length_le_of_subset nd (l₂ := catalogue cores t cut) (by
      intro p hp
      obtain ⟨flat, ok⟩ := List.mem_filter.mp hp
      obtain ⟨sz, roster, budget⟩ := class_bounds p flat ok
      exact fit flat _ _ _ sz roster budget)
  exact Nat.le_trans lengthBound (catalogue_bound _ _ _)

theorem count (q : List Nat → Bool) (k t cut : Nat)
    (class_bounds : ∀ p ∈ flats witness, q p = true →
      blockCount p ≤ k ∧ (blockCount p ≤ t ∨ covered p = true) ∧
      weightedCrossings (read (coreCode p)) corePairs ≤ cut) :
    howMany q ≤ k^32*(numberPages+1)^t*2^cut := by
  apply Nat.le_trans (count_on (words k 32) q t cut ?_)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (words_bound k 32)))
  intro p hp yes
  obtain ⟨sz,roster,cross⟩ := class_bounds p hp yes
  refine ⟨sample_mem k 32 (read p) ?_,roster,cross⟩
  intro u hu
  exact Nat.lt_of_lt_of_le ((own hp u (core_vertex hu)).1) sz

end

section

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in

attribute [local irreducible] witness partitions FlatSupport.flats coeffFuel properZ



theorem twoBlocks : howMany two ≤ slots * extensions 240 := by
  have bounds : ∀ p ∈ flats witness, two p = true →
      blockCount p ≤ 8 ∧
      (blockCount p ≤ 8 ∨ covered p = true) ∧
      weightedCrossings (read (coreCode p)) corePairs ≤ 32 * (3136 - 240) := by
    intro p hp test
    have k : blockCount p ≤ 2 := by
      simpa only [two, decide_eq_true_eq] using test
    have k8 : blockCount p ≤ 8 := Nat.le_trans k (by decide)
    refine ⟨k8, Or.inl k8, CoreCuts.binary_cut (read (coreCode p)) ?_⟩
    intro u hu
    have hv : u < witness.order := by
      rw [order_eq]
      exact Nat.lt_of_lt_of_le hu (by decide : 32 ≤ 100384)
    rw [show read (coreCode p) u = read p u from at_sample 32 (read p) hu]
    exact Nat.lt_of_lt_of_le (own hp u hv).1 k

  have hCount := count two 8 8 (32 * (3136 - 240)) bounds
  have hSlots : 8 ^ 32 * (numberPages + 1) ^ 8 = slots := by
    unfold slots
    exact congrArg (fun n : Nat => 8 ^ 32 * n ^ 8)
      (show numberPages + 1 = 100353 from rfl)
  have hExtensions : (2 : Nat) ^ (32 * (3136 - 240)) = extensions 240 := rfl

  have hRhs :
      8 ^ 32 * (numberPages + 1) ^ 8 * 2 ^ (32 * (3136 - 240)) =
        slots * extensions 240 :=
    (congrArg (fun n : Nat => n * 2 ^ (32 * (3136 - 240))) hSlots).trans
      (congrArg (fun n : Nat => slots * n) hExtensions)
  exact Eq.mp (congrArg (fun n : Nat => howMany two ≤ n) hRhs) hCount


theorem low_two : witnessZ 2 ≤ prefactor * extensions 240 :=
  FiveSums.low_two_of_binary_count twoBlocks Lifting.witness_lift

end

section

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option exponentiation.threshold 1024

private theorem prefactor_small : prefactor < (2 : Nat)^1024 := by
  simp [prefactor]

end

private theorem lower₂_arithmetic : (2 : Nat)^96767 < lower₂ := by
  have cap : prefactor < (2 : Nat)^4095 :=
    Nat.lt_of_lt_of_le prefactor_small (Nat.pow_le_pow_right (by simp) (by simp))
  have errorBound : prefactor * (2 : Nat)^92672 < (2 : Nat)^96767 := by
    calc
      prefactor * (2 : Nat)^92672 < (2 : Nat)^4095 * 2^92672 :=
        Nat.mul_lt_mul_of_pos_right cap (Nat.pow_pos (by simp))
      _ = (2 : Nat)^96767 := (Nat.pow_add 2 4095 92672).symm
  have doubled : (2 : Nat)^96767 + 2^96767 = 2^96768 :=
    (Nat.mul_two ((2 : Nat)^96767)).symm.trans (Nat.pow_succ 2 96767).symm
  have sumLt :
      (2 : Nat)^96767 + prefactor * 2^92672 <
        (2 : Nat)^96767 + 2^96767 :=
    Nat.add_lt_add_left errorBound ((2 : Nat)^96767)
  have sumBound : (2 : Nat)^96767 + prefactor * 2^92672 < 2^96768 :=
    Nat.lt_of_lt_of_le sumLt (Nat.le_of_eq doubled)
  have subBound := Nat.lt_sub_of_add_lt sumBound
  have upperEq : (2 : Nat)^96768 = extensions 112 :=
    congrArg (fun e : Nat => (2 : Nat)^e)
      (show (96768 : Nat) = 32 * (3136 - 112) from rfl)
  have errorEq : (2 : Nat)^92672 = extensions 240 :=
    congrArg (fun e : Nat => (2 : Nat)^e)
      (show (92672 : Nat) = 32 * (3136 - 240) from rfl)
  have rhsEq : (2 : Nat)^96768 - prefactor * 2^92672 = lower₂ :=
    (congrArg (fun n : Nat => n - prefactor * (2 : Nat)^92672) upperEq).trans
      (congrArg (fun n : Nat => extensions 112 - prefactor * n) errorEq)
  exact Eq.mp (congrArg (fun n : Nat => (2 : Nat)^96767 < n) rhsEq) subBound

section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096



attribute [local irreducible] klCoeff properZ extensions prefactor

theorem quadratic_lower : 2^96767 < klCoeff witness 2 := by
  have rowsBound :
      extensions 112 - prefactor * extensions 240 ≤
        witnessZ 100381 - prefactor * extensions 240 :=
    Nat.sub_le_sub_right LeadingFlats.rows_lower (prefactor * extensions 240)
  have errorBound :
      witnessZ 100381 - prefactor * extensions 240 ≤
        witnessZ 100381 - witnessZ 2 :=
    Nat.sub_le_sub_left low_two (witnessZ 100381)
  have lowerBound : lower₂ ≤ witnessZ 100381 - witnessZ 2 := by
    unfold lower₂
    exact Nat.le_trans rowsBound errorBound

  have indexEq : (100383 : Nat) - 2 = 100381 := rfl
  have split : klCoeff witness 2 = witnessZ 100381 - witnessZ 2 :=
    (split_witness (i := 2) (by decide)).trans
      (congrArg (fun j : Nat => witnessZ j - witnessZ 2) indexEq)
  have coeffBound : lower₂ ≤ klCoeff witness 2 :=
    Eq.mp (congrArg (fun n : Nat => lower₂ ≤ n) split.symm) lowerBound
  exact Nat.lt_of_lt_of_le lower₂_arithmetic coeffBound

end

/-- Only crossing estimates on the 32-vertex core enter these two interfaces. -/
def SixCut : Prop := ∀ p ∈ flats witness, six p = true →
    weightedCrossings (read (coreCode p)) corePairs ≤ 32*(3136-60)
def OtherCut : Prop := ∀ p ∈ flats witness, other p = true →
    weightedCrossings (read (coreCode p)) corePairs ≤ 32*(3136-84)

private theorem count_without_roster (q : List Nat → Bool) (k cut : Nat)
    (bounds : ∀ p ∈ flats witness, q p = true →
      blockCount p ≤ k ∧ (blockCount p ≤ 0 ∨ covered p = true) ∧
      weightedCrossings (read (coreCode p)) corePairs ≤ cut) :
    howMany q ≤ k^32 * 2^cut := by
  have h := count q k 0 cut bounds
  simpa only [Nat.pow_zero, Nat.mul_one] using h

theorem counts_of_cuts (s : SixCut) (o : OtherCut) : Counts := by
  refine ⟨twoBlocks, ?_, ?_⟩
  · delta extensions
    exact count_without_roster six 6 (32 * (3136 - 60)) (by
      intro p hp h
      have e : blockCount p = 6 ∧ covered p = true := by
        simpa [six] using h
      exact ⟨Nat.le_of_eq e.1, Or.inr e.2, s p hp h⟩)
  · have bounds : ∀ p ∈ flats witness, other p = true →
        blockCount p ≤ 8 ∧
        (blockCount p ≤ 8 ∨ covered p = true) ∧
        weightedCrossings (read (coreCode p)) corePairs ≤ 32 * (3136 - 84) := by
      intro p hp h
      have e : blockCount p ≤ 6 ∧ ¬ six p = true := by
        simpa [other] using h
      have cap : blockCount p ≤ 8 := Nat.le_trans e.1 (by decide)
      exact ⟨cap, Or.inl cap, o p hp h⟩

    have hCount := count other 8 8 (32 * (3136 - 84)) bounds
    have hSlots : 8 ^ 32 * (numberPages + 1) ^ 8 = slots := by
      unfold slots
      exact congrArg (fun n : Nat => 8 ^ 32 * n ^ 8)
        (show numberPages + 1 = 100353 from rfl)
    have hExtensions : (2 : Nat) ^ (32 * (3136 - 84)) = extensions 84 := rfl
    have hRhs :
        8 ^ 32 * (numberPages + 1) ^ 8 * 2 ^ (32 * (3136 - 84)) =
          slots * extensions 84 :=
      (congrArg (fun n : Nat => n * 2 ^ (32 * (3136 - 84))) hSlots).trans
        (congrArg (fun n : Nat => slots * n) hExtensions)
    exact Eq.mp (congrArg (fun n : Nat => howMany other ≤ n) hRhs) hCount


theorem gap_of_core_cuts (s : SixCut) (o : OtherCut) :
    2^78*(klCoeff FiveSums.W 3*klCoeff FiveSums.W 3) <
      klCoeff FiveSums.W 2*klCoeff FiveSums.W 4 :=
  Lifting.gap_of_counts (counts_of_cuts s o)


end GraphicKL.Encoding
