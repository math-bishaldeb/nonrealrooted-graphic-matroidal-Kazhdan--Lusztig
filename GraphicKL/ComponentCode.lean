import GraphicKL.ComposeFlats

namespace GraphicKL.ComponentCode
open PartitionSums

/-- Canonical set-partition code for the restriction of R to vertices 0,…,n−1. -/
def Represents (n : Nat) (R : Nat → Nat → Prop) (p : List Nat) : Prop :=
  p ∈ partitions n ∧ ∀ u < n, ∀ v < n, (p[u]? = p[v]? ↔ R u v)

theorem children {p : List Nat} {n : Nat} :
    p ∈ partitions (n+1) ↔
      ∃ s ∈ partitions n, ∃ a, a ≤ blockCount s ∧ p = s ++ [a] := by
  change p ∈ (partitions n).flatMap next ↔ _
  constructor
  · intro hp
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨a,ha,e⟩ := List.mem_map.mp h
    exact ⟨s,hs,a,by have := List.mem_range.mp ha; omega,e.symm⟩
  · rintro ⟨s,hs,a,ha,rfl⟩
    exact List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),rfl⟩⟩

private theorem old {p : List Nat} {n i a : Nat} (len : p.length = n) (h : i < n) :
    (p ++ [a])[i]? = p[i]? :=
  List.getElem?_append_left (by omega)

private theorem last {p : List Nat} {n a : Nat} (len : p.length = n) :
    (p ++ [a])[n]? = some a := by
  rw [List.getElem?_append_right (show p.length ≤ n by omega)]
  simp [len]

private theorem earlier {n : Nat} {R : Nat → Nat → Prop} {p : List Nat} {a : Nat}
    (hp : p ∈ partitions n) (h : Represents (n+1) R (p++[a])) :
    Represents n R p := by
  have len := (valid _ _ hp).1
  refine ⟨hp,?_⟩
  intro u hu v hv
  have hvw := h.2 u (by omega) v (by omega)
  simpa only [old (a := a) len hu,old (a := a) len hv] using hvw

private theorem represents_snoc {n a : Nat} {R : Nat → Nat → Prop} (eqv : Equivalence R)
    {p : List Nat} (hp : Represents n R p) (ha : a ≤ blockCount p)
    (matchOld : ∀ u < n, p[u]? = some a ↔ R u n) : Represents (n+1) R (p++[a]) := by
  have len := (valid _ _ hp.1).1
  refine ⟨children.mpr ⟨p,hp.1,a,ha,rfl⟩,?_⟩
  intro u hu v hv
  by_cases un : u < n
  · by_cases vn : v < n
    · simpa only [old (a := a) len un,old (a := a) len vn] using hp.2 u un v vn
    · have vEq : v=n := by omega
      subst v
      rw [old (a := a) len un,last (a := a) len]
      exact matchOld u un
  · have uEq : u=n := by omega
    subst u
    by_cases vn : v < n
    · rw [last (a := a) len,old (a := a) len vn]
      exact ⟨fun h => eqv.symm ((matchOld v vn).mp h.symm),
        fun h => ((matchOld v vn).mpr (eqv.symm h)).symm⟩
    · have vEq : v=n := by omega
      subst v
      exact ⟨fun _ => eqv.refl n,fun _ => rfl⟩

private theorem next_label {n : Nat} {R : Nat → Nat → Prop} (eqv : Equivalence R)
    {p : List Nat} (hp : Represents n R p) :
    ∃ a, a ≤ blockCount p ∧ ∀ u < n, p[u]? = some a ↔ R u n := by
  classical
  have len := (valid _ _ hp.1).1
  by_cases found : ∃ v < n, R v n
  · obtain ⟨v,hv,related⟩ := found
    have bound : v < p.length := by omega
    let a := p[v]
    have lookup : p[v]? = some a := by simp [a,bound]
    have mem := List.mem_of_getElem? lookup
    have small := (ComposeFlats.count_le p _).mp (Nat.le_refl _) a mem
    refine ⟨a,by omega,?_⟩
    intro u hu
    rw [← lookup,hp.2 u hu v hv]
    exact ⟨fun h => eqv.trans h related,fun h => eqv.trans h (eqv.symm related)⟩
  · refine ⟨blockCount p,Nat.le_refl _,?_⟩
    intro u hu
    constructor
    · intro look
      have isOld := List.mem_of_getElem? look
      have absurd := (ComposeFlats.count_le p _).mp (Nat.le_refl _) _ isOld
      omega
    · intro rel
      exact (found ⟨u,hu,rel⟩).elim

private theorem snoc_match {p : List Nat} {a n : Nat} {R : Nat → Nat → Prop}
    (len : p.length=n) (hp : Represents (n+1) R (p++[a])) (u : Nat) (hu : u<n) :
    p[u]? = some a ↔ R u n := by
  simpa only [old (a := a) len hu,last (a := a) len] using hp.2 u (by omega) n (by omega)

private theorem last_unique {p : List Nat} {n a b : Nat} (hp : p ∈ partitions n)
    (ha : a ≤ blockCount p) (hb : b ≤ blockCount p)
    (same : ∀ u < n, p[u]? = some a ↔ p[u]? = some b) : a = b := by
  have v := valid _ _ hp
  have len := v.1
  have oldValue (x : Nat) (hx : x < blockCount p) : ∃ u < n, p[u]? = some x := by
    obtain ⟨u,hu,eq⟩ := List.mem_iff_getElem.mp (v.2.2 x hx)
    exact ⟨u,by omega,by simp [hu,eq]⟩
  by_cases oldA : a < blockCount p
  · obtain ⟨u,hu,ea⟩ := oldValue a oldA
    exact Option.some.inj (ea.symm.trans ((same u hu).mp ea))
  by_cases oldB : b < blockCount p
  · obtain ⟨u,hu,eb⟩ := oldValue b oldB
    exact Option.some.inj (((same u hu).mpr eb).symm.trans eb)
  omega

/-- Restricted-growth enumeration contains exactly one code for each
    equivalence relation on the finite vertex set. The uniqueness clause
    spells out unique existence using types from the bundled standard library. -/
theorem existsUnique_code (n : Nat) (R : Nat → Nat → Prop) (eqv : Equivalence R) :
    ∃ p, Represents n R p ∧ ∀ q, Represents n R q → q = p := by
  induction n with
  | zero =>
    refine ⟨[],⟨by decide,by intro u hu; omega⟩,?_⟩
    intro q hq
    simpa [partitions] using hq.1
  | succ n ih =>
    obtain ⟨p,hp,uniq⟩ := ih
    obtain ⟨a,ha,matchOld⟩ := next_label eqv hp
    refine ⟨p++[a],represents_snoc eqv hp ha matchOld,?_⟩
    intro q hq
    obtain ⟨s,hs,b,hb,e⟩ := children.mp hq.1
    subst q
    have sEq := uniq s (earlier hs hq)
    subst s
    have len := (valid _ _ hp.1).1
    have ba : b = a := last_unique hp.1 hb ha (fun u hu =>
      (snoc_match len hq u hu).trans (matchOld u hu).symm)
    rw [ba]

end GraphicKL.ComponentCode
