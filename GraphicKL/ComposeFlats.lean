import GraphicKL.CompleteQuotients

namespace GraphicKL.ComposeFlats
open PartitionSums CompleteQuotients

def fuse (p q : List Nat) : List Nat := p.map fun i => q[i]?.getD 0

private theorem bound_fold (p : List Nat) (b k : Nat) :
    p.foldl (fun t x => max t (x + 1)) b ≤ k ↔
      b ≤ k ∧ ∀ x ∈ p, x < k := by
  induction p generalizing b with
  | nil => simp
  | cons a as ih =>
    have hm : max b (a + 1) ≤ k ↔ b ≤ k ∧ a < k := by
      by_cases h : b ≤ a + 1
      · rw [Nat.max_eq_right h]
        omega
      · rw [Nat.max_eq_left (by omega : a + 1 ≤ b)]
        omega
    simp only [List.foldl_cons, ih, List.forall_mem_cons, hm, and_assoc]

theorem count_le (p : List Nat) (k : Nat) :
    blockCount p ≤ k ↔ ∀ x ∈ p, x < k := by
  simpa [blockCount] using bound_fold p 0 k

private theorem fuse_at {p q : List Nat} {v i b : Nat}
    (x : p[v]? = some i) (y : q[i]? = some b) : (fuse p q)[v]? = some b := by
  simp [fuse,List.getElem?_map,x,y]

/-- Membership in a composite fiber factors through membership at each
    level. This also handles queries for nonexistent labels. -/
theorem fiber {p q : List Nat} (hq : q.length = blockCount p) (v b : Nat) :
    v ∈ members (fuse p q) b ↔ ∃ i ∈ members q b, v ∈ members p i := by
  constructor
  · intro hv
    obtain ⟨bound,x⟩ := mem_members.mp hv
    have vp : v < p.length := by simpa [fuse] using bound
    let i := p[v]
    have pix : p[v]? = some i := by simp [i,vp]
    have mem := List.mem_of_getElem? pix
    have iq : i < q.length := by rw [hq]; exact (count_le p _).mp (Nat.le_refl _) i mem
    let u := q[i]
    have qu : q[i]? = some u := by simp [u,iq]
    have equal : u = b := Option.some.inj ((fuse_at pix qu).symm.trans x)
    exact ⟨i,mem_members.mpr ⟨iq,equal ▸ qu⟩,mem_members.mpr ⟨vp,pix⟩⟩
  · rintro ⟨i,hi,hv⟩
    have a := mem_members.mp hv
    have z := mem_members.mp hi
    exact mem_members.mpr ⟨by simpa [fuse] using a.1,fuse_at a.2 z.2⟩

theorem symbols {g : Graph} {p q : List Nat} (hp : p ∈ partitions g.order)
    (hq : q.length = blockCount p) (b : Nat) : b ∈ fuse p q ↔ b ∈ q := by
  constructor
  · intro h
    obtain ⟨v,hv,hb⟩ := List.mem_iff_getElem.mp h
    have hit := (fiber hq v b).mp (mem_members.mpr ⟨hv,by simp [hv,hb]⟩)
    obtain ⟨i,hi,_⟩ := hit
    exact List.mem_of_getElem? (mem_members.mp hi).2
  · intro h
    obtain ⟨i,hi,hb⟩ := List.mem_iff_getElem.mp h
    have inP := (valid _ _ hp).2.2 i (by omega)
    obtain ⟨v,hv⟩ := List.getElem?_of_mem inP
    exact List.mem_of_getElem? (fuse_at hv (show q[i]? = some b by simp [hi,hb]))

private theorem bool_ext {a b : Bool} (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem quotient_agrees {g : Graph} {p q : List Nat} (hp : p ∈ partitions g.order)
    (hq : q.length = blockCount p) :
    quotient (quotient g p) q = quotient g (fuse p q) := by
  have n : blockCount q = blockCount (fuse p q) := by
    apply Nat.le_antisymm
    · apply (count_le q _).mpr
      intro x hx
      exact (count_le _ _).mp (Nat.le_refl _) x ((symbols hp hq x).mpr hx)
    · apply (count_le _ _).mpr
      intro x hx
      exact (count_le q _).mp (Nat.le_refl _) x ((symbols hp hq x).mp hx)
  suffices adj : (quotient (quotient g p) q).adj = (quotient g (fuse p q)).adj by
    change Graph.mk (blockCount q) _ = Graph.mk (blockCount (fuse p q)) _
    exact congr (congrArg Graph.mk n) adj
  funext a b
  apply bool_ext
  simp only [quotient,Bool.and_eq_true,bne_iff_ne,List.any_eq_true]
  constructor
  · rintro ⟨ab,i,hi,j,hj,_,v,hv,w,hw,edge⟩
    exact ⟨ab,v,(fiber hq v a).mpr ⟨i,hi,hv⟩,w,(fiber hq w b).mpr ⟨j,hj,hw⟩,edge⟩
  · rintro ⟨ab,v,hv,w,hw,edge⟩
    obtain ⟨i,hi,iv⟩ := (fiber hq v a).mp hv
    obtain ⟨j,hj,jw⟩ := (fiber hq w b).mp hw
    have neq : i ≠ j := by
      have x := (mem_members.mp hi).2
      have y := (mem_members.mp hj).2
      intro e
      subst j
      grind
    exact ⟨ab,i,hi,j,hj,neq,v,iv,w,jw,edge⟩

theorem injective_on_quotient_codes {g : Graph} {p q s : List Nat}
    (hp : p ∈ partitions g.order) (hq : q.length = blockCount p)
    (hs : s.length = blockCount p) (h : fuse p q = fuse p s) : q = s := by
  apply List.ext_getElem
  · omega
  · intro i iq is'
    obtain ⟨v,hv⟩ := List.getElem?_of_mem ((valid _ _ hp).2.2 i (by omega))
    have qu : q[i]? = some q[i] := by simp [iq]
    have su : s[i]? = some s[i] := by simp [is']
    have a := fuse_at hv qu
    have b := fuse_at hv su
    rw [h] at a
    exact Option.some.inj (a.symm.trans b)

end GraphicKL.ComposeFlats
