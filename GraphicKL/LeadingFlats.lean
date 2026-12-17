import GraphicKL.CompleteQuotients
import GraphicKL.Vertices

namespace GraphicKL.LeadingFlats
open PartitionSums PageExtensions CompleteQuotients

private def labels (f : Nat → Nat) := (List.range 32).map f

private theorem labels_length (f : Nat → Nat) : (labels f).length = 32 := by
  simp only [labels, List.length_map, List.length_range]

private def legal (p : List Nat) : List Nat → Bool
  | [] => true
  | a::as => a.ble (blockCount p) && legal (p++[a]) as

private theorem legal_mem (p xs : List Nat) (hp : p ∈ partitions p.length)
    (h : legal p xs = true) : p++xs ∈ partitions (p++xs).length := by
  induction xs generalizing p with
  | nil => simpa using hp
  | cons a as ih =>
    have ok : a ≤ blockCount p ∧ legal (p++[a]) as = true := by simpa [legal, Nat.ble_eq] using h
    have next_mem : p++[a] ∈ partitions (p++[a]).length := by
      rw [List.length_append]
      change p++[a] ∈ (partitions p.length).flatMap next
      exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),rfl⟩⟩
    simpa using ih (p++[a]) next_mem ok.2

private theorem append_old (p xs : List Nat) (hp : p ∈ partitions p.length)
    (h : ∀ a ∈ xs, a < blockCount p) :
    p++xs ∈ partitions (p++xs).length ∧ blockCount (p++xs) = blockCount p := by
  induction xs generalizing p with
  | nil => simpa using hp
  | cons a as ih =>
    have ha := h a (by simp)
    have hc : blockCount (p++[a]) = blockCount p := by rw [count_append] <;> omega
    have hp' := legal_mem p [a] hp (by simp [legal, Nat.ble_eq, Nat.le_of_lt ha])
    have rest := ih (p++[a]) hp' (fun x hx => by rw [hc]; exact h x (by simp [hx]))
    simpa [hc] using rest

private theorem lookup_labels (f : Nat → Nat) (s : List Nat) (v : Nat) (hv : v < 32) :
    (labels f ++ s)[v]? = some (f v) := by
  have h : v < (labels f).length := by rwa [labels_length]
  rw [List.getElem?_append_left h]
  simp [labels,hv]

theorem page_length (es : List Edge) : (pageEdges es).length = pageTotal es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [pageEdges,pageTotal] at ih ⊢ <;> omega

theorem decode_index (es : List Edge) (i : Nat) :
    pageEnds es i = (pageEdges es)[i]? := by
  induction es generalizing i with
  | nil => simp [pageEnds,pageEdges]
  | cons e es ih =>
    change (if i < pageCount e then some e else pageEnds es (i-pageCount e)) =
      (List.replicate (pageCount e) e ++ pageEdges es)[i]?
    by_cases h : i < pageCount e
    · simp [h,List.getElem?_append_left (show i < (List.replicate (pageCount e) e).length by simpa)]
    · rw [ite_eq_right h,List.getElem?_append_right (by simp <;> omega)]
      simpa using ih (i-pageCount e)

private theorem assigned (f : Nat → Nat) (es : List Edge) {xs : List Nat}
    (h : xs ∈ assignments f es) :
    xs.length = es.length ∧ ∀ i < xs.length, ∃ a b, es[i]? = some (a,b) ∧
      (xs[i]? = some (f a) ∨ xs[i]? = some (f b)) := by
  induction es generalizing xs with
  | nil => have eq : xs = [] := by simpa [assignments] using h
           simp [eq]
  | cons e es ih =>
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp hm
    subst xs
    obtain ⟨len,idx⟩ := ih ht
    refine ⟨by simp [len],?_⟩
    intro i hi
    cases i with
    | zero =>
      refine ⟨e.1,e.2,by simp,?_⟩
      by_cases eq : f e.1 = f e.2 <;> simp [options,eq] at hc ⊢ <;> grind
    | succ i => simpa using idx i (by simpa using hi)

private theorem tails_nodup (f : Nat → Nat) (es : List Edge) :
    (assignments f es).Nodup := by
  induction es with
  | nil => simp [assignments]
  | cons e es ih =>
    have tagged (c : Nat) : ((assignments f es).map (c :: ·)).Nodup := by
      have aux (xs : List (List Nat)) (nd : xs.Nodup) : (xs.map (c :: ·)).Nodup := by
        induction xs with
        | nil => simp
        | cons x xs rec =>
          obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
          apply List.nodup_cons.mpr
          exact ⟨by simpa using hx,rec hn⟩
      exact aux _ ih
    by_cases h : f e.1 = f e.2
    · simpa [assignments,options,h] using tagged (f e.1)
    · simp only [assignments,options,ite_eq_right h,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      apply List.pairwise_append.mpr
      refine ⟨tagged _,tagged _,?_⟩
      intro x hx y hy eq
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact h (List.cons.inj eq).1

private def coverage (p : List Nat) (b : Nat) :=
  ∀ u ∈ members p b, ∃ y ∈ members p b, y < 32 ∧ (y = u ∨ witness.adj y u = true)

section

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem page_covered (f : Nat → Nat) {xs : List Nat}
    (hx : xs ∈ assignments f (pageEdges corePairs)) (b : Nat) :
    coverage (labels f ++ xs) b := by
  obtain ⟨len,idx⟩ := assigned f _ hx
  rw [page_length] at len
  intro u hu
  obtain ⟨bound,lookup⟩ := mem_members.mp hu
  have size : (labels f ++ xs).length = witness.order := by
    change (labels f ++ xs).length = 32 + pageTotal corePairs
    rw [List.length_append, labels_length, len]
  by_cases small : u < 32
  · exact ⟨u,hu,small,Or.inl rfl⟩
  have tail : u-32 < xs.length := by
    rw [List.length_append, labels_length] at bound
    omega
  obtain ⟨a,c,edge,endpoint⟩ := idx (u-32) tail
  obtain ⟨v,w,ord,hw,decoded⟩ := Vertices.page_endpoints u (by omega) (by omega)
  rw [decode_index,edge] at decoded
  have eq : (a,c) = (v,w) := Option.some.inj decoded
  have pa : a = v := congrArg Prod.fst eq
  have pc : c = w := congrArg Prod.snd eq
  have old : xs[u-32]? = some b := by
    have h : (labels f).length ≤ u := by rw [labels_length]; omega
    rw [List.getElem?_append_right h, labels_length] at lookup
    exact lookup
  have lift (y : Nat) (hy : y < 32) (label : f y = b) (he : y = a ∨ y = c) :
      y ∈ members (labels f ++ xs) b ∧ witness.adj y u = true := by
    constructor
    · exact mem_members.mpr
        ⟨by rw [List.length_append, labels_length]; omega,
          by rw [lookup_labels f xs y hy, label]⟩
    · have ed : pageEnds corePairs (u - 32) = some (a, c) :=
        (decode_index corePairs (u - 32)).trans edge
      change
        (if y < 32 then
          if u < 32 then y != u else isSpoke y u
        else
          if u < 32 then isSpoke u y else false) = true
      simp only [ite_eq_left hy, ite_eq_right small]
      change (match pageEnds corePairs (u - 32) with
        | none => false
        | some (v, w) => y == v || y == w) = true
      rw [ed]
      rcases he with hya | hyc
      · simp [hya]
      · simp [hyc]
  rcases endpoint with ha|hc
  · have hy := lift a (by omega) (Option.some.inj (ha.symm.trans old)) (Or.inl rfl)
    exact ⟨a,hy.1,by omega,Or.inr hy.2⟩
  · have hy := lift c (by omega) (Option.some.inj (hc.symm.trans old)) (Or.inr rfl)
    exact ⟨c,hy.1,by omega,Or.inr hy.2⟩

private theorem two_steps (g : Graph) (r : Nat) (ts : List Nat)
    (h : ∀ u ∈ r::ts, ∃ y ∈ r::ts,
      (r = y ∨ g.adj r y = true) ∧ (y = u ∨ g.adj y u = true)) :
    connectedBlock g (r::ts) = true := by
  cases ts with
  | nil => simp [connectedBlock,List.range_succ]
  | cons s ss =>
    let vs := r::s::ss
    have all (x : Nat) (hx : x ∈ vs) :
        x ∈ advance g vs (advance g vs [r]) := by
      obtain ⟨y,hy,ry,yx⟩ := h x hx
      have seen : y ∈ advance g vs [r] := by
        apply advance_mem.mpr
        exact ⟨hy,ry.elim (fun e => Or.inl (by simp [e])) (fun he => Or.inr ⟨r,by simp,he⟩)⟩
      apply advance_mem.mpr
      exact ⟨hx,yx.elim (fun e => Or.inl (e ▸ seen)) (fun he => Or.inr ⟨y,seen,he⟩)⟩
    change (vs.all (fun x => (visits g vs [r] (List.range vs.length)).contains x)) = true
    have len : 2 ≤ (List.range vs.length).length := by simp [vs]
    cases he : List.range vs.length with
    | nil => simp [he] at len
    | cons a l =>
      cases l with
      | nil => simp [he] at len
      | cons b bs =>
        apply List.all_eq_true.mpr
        intro x hx
        simpa [visits] using persists (g := g) bs hx (all x hx)

private theorem members_split (p s : List Nat) (b : Nat) :
    ∃ more, members (p++s) b = members p b ++ more := by
  simp only [members, List.length_append, List.range_add, List.filter_append]
  have prefixFilter :
      (List.range p.length).filter (fun v => (p ++ s)[v]? == some b) =
        (List.range p.length).filter (fun v => p[v]? == some b) := by
    apply List.filter_congr
    intro x hx
    rw [List.getElem?_append_left (List.mem_range.mp hx)]
  rw [prefixFilter]
  exact ⟨(List.map (fun x => p.length + x) (List.range s.length)).filter
    (fun v => (p ++ s)[v]? == some b), rfl⟩

private structure CoreLabels (f : Nat → Nat) (k : Nat) : Prop where
  legalCore : legal [] (labels f) = true
  blocks : blockCount (labels f) = k
  small : ∀ u : Fin 32, f u.val < k
  firstCore : ∀ b : Fin k, ((members (labels f) b.val).head?).isSome = true

private theorem core_mem {f k} (h : CoreLabels f k) {b : Nat} (hb : b < k) :
    ∃ r ts, members (labels f) b = r::ts ∧ r < 32 := by
  have first := h.firstCore ⟨b,hb⟩
  cases eq : members (labels f) b with
  | nil => simp [eq] at first
  | cons r ts =>
    have hr : r ∈ members (labels f) b := by simp [eq]
    refine ⟨r,ts,rfl,?_⟩
    simpa [labels] using (mem_members.mp hr).1

private theorem witness_order_pages : witness.order = 32 + pageTotal corePairs := rfl

private theorem witness_core_adj (a b : Nat) (ha : a < 32) (hb : b < 32)
    (ne : a ≠ b) : witness.adj a b = true := by
  change (if a < 32 then
    if b < 32 then a != b else isSpoke a b
  else if b < 32 then isSpoke b a else false) = true
  simp only [ite_eq_left ha, ite_eq_left hb, bne_iff_ne]
  exact ne


private theorem quotient_order (g : Graph) (p : List Nat) :
    (quotient g p).order = blockCount p := rfl

private theorem empty_partition : ([] : List Nat) ∈ partitions 0 := by
  simp [partitions]

end

section

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

attribute [local irreducible] PageExtensions.assignments PageExtensions.pageEdges
  corePairs partitions witness

private theorem flat_of_assignment {f k} (h : CoreLabels f k) (hk : k ≤ 8)
    {xs : List Nat} (hx : xs ∈ assignments f (pageEdges corePairs)) :
    let p := labels f ++ xs
    p ∈ FlatSupport.flats witness ∧ blockCount p = k ∧ IsClique (quotient witness p) := by
  let p := labels f ++ xs
  obtain ⟨len, idx⟩ := assigned f (pageEdges corePairs) hx
  have lengthEq : xs.length = pageTotal corePairs := len.trans (page_length corePairs)
  have bounds (x : Nat) (hx' : x ∈ xs) : x < blockCount (labels f) := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hx'
    obtain ⟨a,b,edge,labels'⟩ := idx i hi
    have d : pageEnds corePairs i = some (a,b) := (decode_index corePairs i).trans edge
    have pageBound : 32 + i < witness.order := by
      rw [witness_order_pages, ← lengthEq]
      omega
    have v := Vertices.page_endpoints (32+i) (by omega) pageBound
    obtain ⟨u,w,uw,wb,v⟩ := v
    rw [show 32 + i - 32 = i by omega] at v
    have e : (a,b) = (u,w) := Option.some.inj (d.symm.trans v)
    have au : a = u := congrArg Prod.fst e
    have bw : b = w := congrArg Prod.snd e
    rw [h.blocks]
    have look : xs[i]? = some x := by simp [hi,eq]
    rcases labels' with A|B
    · have : x = f a := Option.some.inj (look.symm.trans A)
      rw [this]; exact h.small ⟨a,by omega⟩
    · have : x = f b := Option.some.inj (look.symm.trans B)
      rw [this]; exact h.small ⟨b,by omega⟩
  have legal' : labels f ∈ partitions (labels f).length := by
    simpa using legal_mem [] (labels f) empty_partition h.legalCore
  obtain ⟨mem,card⟩ := append_old _ xs legal' bounds
  rw [h.blocks] at card
  have order : p.length = witness.order := by
    change (labels f ++ xs).length = witness.order
    rw [witness_order_pages, List.length_append, labels_length, lengthEq]
  have mem' : p ∈ partitions witness.order := by rw [← order]; exact mem
  have core (b : Nat) (hb : b < k) :
      ∃ r ts, members p b = r::ts ∧ r < 32 := by
    obtain ⟨r,ts,head,hr⟩ := core_mem h hb
    obtain ⟨more,eq⟩ := members_split (labels f) xs b
    exact ⟨r,ts++more,by simpa [p,head] using eq,hr⟩
  have connected (b : Nat) (hb : b < k) : connectedBlock witness (members p b) = true := by
    obtain ⟨r,ts,head,hr⟩ := core b hb
    rw [head]
    apply two_steps
    intro u hu
    obtain ⟨y,hy,coreY,edge⟩ := page_covered f hx b u (by change u ∈ members p b; rw [head]; exact hu)
    refine ⟨y,by simpa only [← head] using hy,?_,edge⟩
    by_cases e : r = y
    · exact Or.inl e
    · exact Or.inr (witness_core_adj _ _ hr coreY e)
  refine ⟨?_, card, ?_⟩
  · simp only [FlatSupport.flats, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    refine ⟨mem', by rw [card, order_eq] <;> omega, ?_⟩
    intro b hb
    have hb' := List.mem_range.mp hb
    rw [card] at hb'
    exact connected b hb'
  · intro a ha b hb ne
    have ha' : a < k := (quotient_order witness p).trans card ▸ ha
    have hb' : b < k := (quotient_order witness p).trans card ▸ hb
    obtain ⟨x, tx, ex, hx'⟩ := core a ha'
    obtain ⟨y, ty, ey, hy'⟩ := core b hb'
    have xm : x ∈ members p a := by simp [ex]
    have ym : y ∈ members p b := by simp [ey]
    have xa := (mem_members.mp xm).2
    have yb := (mem_members.mp ym).2
    have xy : x ≠ y := by
      intro e
      subst y
      exact ne (Option.some.inj (xa.symm.trans yb))
    simp only [quotient, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
    exact ⟨ne, x, xm, y, ym, witness_core_adj x y hx' hy' xy⟩

end

private theorem threshold_mass {α : Type} (ps : List α) (f : α → Nat) (c : Nat) :
    (ps.filter (fun p => c.ble (f p))).length * c ≤ (ps.map f).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases test : c.ble (f p) with
    | false =>
      simp only [List.filter_cons, test, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons]
      omega
    | true =>
      have head : c ≤ f p := by simpa only [Nat.ble_eq] using test
      simpa only [List.filter_cons, test, ite_eq_left rfl, ite_true, List.length_cons,
        List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using
        Nat.add_le_add head ih

section

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

attribute [local irreducible] PageExtensions.assignments PageExtensions.pageEdges
  corePairs witness partitions quotient FlatSupport.flats properZ coeffFuel

private theorem leading_lower {f : Nat → Nat} {k : Nat} (h : CoreLabels f k) (hk : k ≤ 8)
    (i : Nat) (hi : i+1 ≤ k) :
    (assignments f (pageEdges corePairs)).length * table k (k-1-i) ≤ witnessZ (100383-i) := by
  let c := table k (k-1-i)
  let term := FlatSupport.term witness.order witness (100383-i)
  let good := (FlatSupport.flats witness).filter (fun p => c.ble (term p))
  let suffixes := good.map (fun p => p.drop 32)
  have incl : assignments f (pageEdges corePairs) ⊆ suffixes := by
    intro xs hx
    let p := labels f ++ xs
    obtain ⟨flat, hk', clique⟩ := flat_of_assignment h hk (xs := xs) hx
    have order : (quotient witness p).order = k := (quotient_order witness p).trans hk'
    have val : term p = c := by
      have diff : witness.order - blockCount p ≤ 100383-i := by
        rw [order_eq, hk']
        omega
      have degree : 100383-i-(witness.order-blockCount p) = k-1-i := by
        rw [order_eq, hk']
        omega
      change (if witness.order - blockCount p ≤ 100383-i then
        coeffFuel witness.order (quotient witness p)
          (100383-i-(witness.order-blockCount p)) else 0) = c
      rw [ite_eq_left diff, degree]
      have eq := table_correct witness.order (quotient witness p) (k-1-i) clique
        (by rw [order]; exact hk) (by rw [order, order_eq]; omega)
      rw [order] at eq
      exact eq
    change xs ∈ good.map (fun q => q.drop 32)
    apply List.mem_map.mpr
    refine ⟨p, ?_, ?_⟩
    · change p ∈ (FlatSupport.flats witness).filter (fun q => c.ble (term q))
      refine List.mem_filter.mpr ⟨flat, ?_⟩
      simp only [Nat.ble_eq, val, Nat.le_refl]
    · change (labels f ++ xs).drop 32 = xs
      rw [← labels_length f]
      simp
  have lens : (assignments f (pageEdges corePairs)).length ≤ good.length := by
    have le := (tails_nodup f (pageEdges corePairs)).length_le_of_subset incl
    change (assignments f (pageEdges corePairs)).length ≤
      (good.map (fun p => p.drop 32)).length at le
    rwa [List.length_map] at le
  change (assignments f (pageEdges corePairs)).length * c ≤
    properZ witness.order witness (100383-i)
  rw [FlatSupport.proper_eq]
  change (assignments f (pageEdges corePairs)).length * c ≤
    ((FlatSupport.flats witness).map term).sum
  have massBound : good.length * c ≤ ((FlatSupport.flats witness).map term).sum :=
    threshold_mass (FlatSupport.flats witness) term c
  exact Nat.le_trans (Nat.mul_le_mul_right c lens) massBound

end

section

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem coreLabels_of_checks (f : Nat → Nat) (k : Nat)
    (legalCore : legal [] (labels f) = true)
    (blocks : blockCount (labels f) = k)
    (small : (List.range 32).all (fun u => (f u).blt k) = true)
    (firstCore : (List.range k).all (fun b => ((members (labels f) b).head?).isSome) = true) :
    CoreLabels f k := by
  refine ⟨legalCore, blocks, ?_, ?_⟩
  · intro u
    have checked := List.all_eq_true.mp small u.val (List.mem_range.mpr u.isLt)
    simpa only [Nat.blt_eq] using checked
  · intro b
    exact List.all_eq_true.mp firstCore b.val (List.mem_range.mpr b.isLt)

private theorem rowsCore : CoreLabels row 4 :=
  coreLabels_of_checks row 4 (by rfl') (by rfl') (by rfl') (by rfl')

private theorem columnsCore : CoreLabels column 8 :=
  coreLabels_of_checks column 8 (by rfl') (by rfl') (by rfl') (by rfl')

end

section

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

attribute [local irreducible] PageExtensions.assignments PageExtensions.pageEdges
  extensions properZ witness

private theorem specialize_lower {n m a b j k : Nat}
    (h : n * a ≤ witnessZ j) (count : n = m) (value : a = b) (degree : j = k) :
    m * b ≤ witnessZ k := by
  cases count
  cases value
  cases degree
  exact h

/-- First bound in the five-flat-sum certificate, specialized to the graph. -/
theorem rows_lower : extensions 112 ≤ witnessZ 100381 := by
  have h : extensions 112 * 1 ≤ witnessZ 100381 :=
    specialize_lower
      (leading_lower (f := row) (k := 4) rowsCore (by omega) 2 (by omega))
      leading_assignment_counts.1
      (show table 4 (4 - 1 - 2) = 1 by rfl)
      (show (100383 : Nat) - 2 = 100381 by rfl)
  simpa only [Nat.mul_one] using h

/-- Fourth bound in the five-flat-sum certificate, specialized to the graph. -/
theorem columns_lower : 735 * extensions 0 ≤ witnessZ 100379 := by
  have h : extensions 0 * 735 ≤ witnessZ 100379 :=
    specialize_lower
      (leading_lower (f := column) (k := 8) columnsCore (by omega) 4 (by omega))
      leading_assignment_counts.2
      (show table 8 (8 - 1 - 4) = 735 by rfl)
      (show (100383 : Nat) - 4 = 100379 by rfl)
  rw [Nat.mul_comm 735 (extensions 0)]
  exact h

end

theorem estimates_of_upper
    (lowTwo : witnessZ 2 ≤ prefactor * extensions 240)
    (highThree : witnessZ 100380 ≤ upper₃)
    (lowFour : witnessZ 4 ≤ prefactor * extensions 60) : PartitionEstimates :=
  ⟨rows_lower,lowTwo,highThree,columns_lower,lowFour⟩

theorem gap_of_upper
    (lowTwo : witnessZ 2 ≤ prefactor * extensions 240)
    (highThree : witnessZ 100380 ≤ upper₃)
    (lowFour : witnessZ 4 ≤ prefactor * extensions 60) :
    2^78 * (klCoeff witness 3 * klCoeff witness 3) < klCoeff witness 2 * klCoeff witness 4 :=
  gap_of_flatBounds (flatBounds_of_partitionEstimates (estimates_of_upper lowTwo highThree lowFour))

end GraphicKL.LeadingFlats
