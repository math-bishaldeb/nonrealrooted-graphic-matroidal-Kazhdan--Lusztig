import GraphicKL.ComposeFlats
import GraphicKL.Vertices

namespace GraphicKL.FlatConnectivity
open CompleteQuotients ComposeFlats PartitionSums FlatSupport

def Symmetric (g : Graph) := ∀ u v, g.adj u v = g.adj v u

def ClosedOn (g : Graph) (vs : List Nat) (P : Nat → Prop) :=
  ∀ x ∈ vs, P x → ∀ y ∈ vs, g.adj x y = true → P y

def Spreads (g : Graph) (vs : List Nat) :=
  ∀ P : Nat → Prop, ClosedOn g vs P → ∀ x ∈ vs, P x → ∀ y ∈ vs, P y

theorem quotient_symmetric {g : Graph} (h : Symmetric g) (p : List Nat) :
    Symmetric (quotient g p) := by
  have reverse {a b : Nat} (e : (quotient g p).adj a b = true) :
      (quotient g p).adj b a = true := by
    simp only [quotient, Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at e ⊢
    obtain ⟨ne, x, hx, y, hy, xy⟩ := e
    exact ⟨Ne.symm ne, y, hy, x, hx, (h x y) ▸ xy⟩
  intro a b
  cases h₁ : (quotient g p).adj a b with
  | false =>
    cases h₂ : (quotient g p).adj b a with
    | false => rfl
    | true => exact h₁.symm.trans (reverse h₂)
  | true =>
    cases h₂ : (quotient g p).adj b a with
    | false => exact (reverse h₁).symm.trans h₂
    | true => rfl



theorem spreads_of_test {g : Graph} (sym : Symmetric g) {vs : List Nat}
    (c : connectedBlock g vs = true) : Spreads g vs := by
  cases vs with
  | nil => simp [connectedBlock] at c
  | cons r ts =>
    intro P closed x hx px y hy
    have fromRoot (Q : Nat → Prop) (hq : ClosedOn g (r::ts) Q) (hr : Q r) :
        ∀ v ∈ r::ts, Q v := by
      let A := fun v => v ∈ r::ts ∧ Q v
      have init : A r := ⟨by simp,hr⟩
      have all := PageBlocks.connected_invariant g r ts A c init (by
        intro u hu v hv uv
        exact ⟨hv,hq u hu.1 hu.2 v hv uv⟩)
      exact fun v hv => (all v hv).2
    by_cases pr : P r
    · exact fromRoot P closed pr y hy
    · have out := fromRoot (fun v => ¬P v) (by
        intro u hu nu v hv uv pv
        exact nu (closed v hv pv u hu ((sym u v) ▸ uv))) pr
      exact False.elim (out x hx px)

/-- Each expansion either covers the entire block or adds a new vertex.
    Count visited vertices instead of enumerating simple paths. -/
private theorem fills {g : Graph} {vs : List Nat} (nd : vs.Nodup) (conn : Spreads g vs)
    (steps seen : List Nat) (ns : seen.Nodup) (sub : seen ⊆ vs)
    (nonempty : ∃ x, x ∈ seen)
    (budget : vs.length ≤ seen.length + steps.length) :
    vs ⊆ visits g vs seen steps := by
  induction steps generalizing seen with
  | nil =>
    intro u hu
    change u ∈ seen
    apply Classical.byContradiction
    intro absent
    have nn : (u :: seen).Nodup := List.nodup_cons.mpr ⟨absent, ns⟩
    have le := nn.length_le_of_subset (l₂ := vs) (by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact hu
      · exact sub old)
    simp at le budget
    omega
  | cons step steps ih =>
    let nxt := advance g vs seen
    have keep : seen ⊆ nxt := by
      intro z hz
      exact advance_mem.mpr ⟨sub hz, Or.inl hz⟩
    have inVs : nxt ⊆ vs := by
      intro z hz
      exact (advance_mem.mp hz).1
    obtain ⟨x, hx⟩ := nonempty
    by_cases newVertex : ∃ u ∈ nxt, u ∉ seen
    · obtain ⟨u, un, us⟩ := newVertex
      have nn : (u :: seen).Nodup := List.nodup_cons.mpr ⟨us, ns⟩
      have le := nn.length_le_of_subset (l₂ := nxt) (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | old
        · exact un
        · exact keep old)
      have nextND : nxt.Nodup := by
        change (vs.filter _).Nodup
        exact nd.filter _
      exact ih nxt nextND inVs ⟨x, keep hx⟩ (by
        simp at le budget
        omega)
    · have old : ∀ u ∈ nxt, u ∈ seen := by
        intro u hu
        apply Classical.byContradiction
        intro absent
        exact newVertex ⟨u, hu, absent⟩
      have closed : ClosedOn g vs (fun y => y ∈ seen) := by
        intro a _ ha b hb ab
        exact old b (advance_mem.mpr ⟨hb, Or.inr ⟨a, ha, ab⟩⟩)
      intro y hy
      exact persists (g := g) (step :: steps) hy (conn _ closed x (sub hx) hx y hy)


theorem test_of_spreads {g : Graph} {vs : List Nat} (nd : vs.Nodup) (ne : vs ≠ [])
    (conn : Spreads g vs) : connectedBlock g vs = true := by
  cases vs with
  | nil => contradiction
  | cons r rs =>
    let vs := r::rs
    change (vs.all (fun u => (visits g vs [r] (List.range vs.length)).contains u)) = true
    apply List.all_eq_true.mpr
    intro u hu
    have sub : [r] ⊆ vs := by intro x hx; simp at hx; simp [vs,hx]
    have all := fills nd conn (List.range vs.length) [r] (by simp) sub ⟨r,by simp⟩
      (by simp [vs] <;> omega)
    simpa using all hu

theorem connected_fiber {g : Graph} (sym : Symmetric g) {p q : List Nat}
    (hp : p ∈ flats g) (hq : q ∈ flats (quotient g p)) (b : Nat) (hb : b < blockCount q) :
    connectedBlock g (members (fuse p q) b) = true := by
  have pcode : p ∈ partitions g.order := (List.mem_filter.mp hp).1
  have qcode : q ∈ partitions (blockCount p) := (List.mem_filter.mp hq).1
  have qlen := (valid _ _ qcode).1
  have each {k : Graph} {s : List Nat} (hs : s ∈ flats k) (i : Nat) (hi : i < blockCount s) :
      connectedBlock k (members s i) = true := by
    have test := (List.mem_filter.mp hs).2
    simp at test
    exact test.2 i hi
  have nd : (members (fuse p q) b).Nodup := by
    unfold members
    exact List.nodup_range.filter _
  have bq := (valid _ _ qcode).2.2 b hb
  obtain ⟨v,vbound,veq⟩ := List.mem_iff_getElem.mp ((symbols pcode qlen b).mpr bq)
  have vm : v ∈ members (fuse p q) b := by
    apply mem_members.mpr
    exact ⟨vbound,by simp [vbound,veq]⟩
  apply test_of_spreads nd (by intro e; simp [e] at vm)
  intro P closed x hx px y hy
  obtain ⟨i,iq,ix⟩ := (fiber qlen x b).mp hx
  obtain ⟨j,jq,jy⟩ := (fiber qlen y b).mp hy
  let A := fun k => ∀ u ∈ members p k, P u
  have propagate (k : Nat) (kb : k ∈ members q b) {u : Nat} (ku : u ∈ members p k)
      (pu : P u) : A k := by
    have inK : k < blockCount p := by have := (mem_members.mp kb).1; omega
    apply spreads_of_test sym (each hp k inK) P _ u ku pu
    intro a ka pa z kz e
    exact closed a ((fiber qlen a b).mpr ⟨k,kb,ka⟩) pa z ((fiber qlen z b).mpr ⟨k,kb,kz⟩) e
  have outer : ClosedOn (quotient g p) (members q b) A := by
    intro a ab pa z zb az
    simp only [quotient,Bool.and_eq_true,bne_iff_ne,List.any_eq_true] at az
    obtain ⟨_,s,sa,t,tz,st⟩ := az
    have tgood := closed s ((fiber qlen s b).mpr ⟨a,ab,sa⟩) (pa s sa)
      t ((fiber qlen t b).mpr ⟨z,zb,tz⟩) st
    exact propagate z zb tz tgood
  exact spreads_of_test (quotient_symmetric sym p) (each hq b hb) A outer i iq
    (propagate i iq ix px) j jq y jy

end GraphicKL.FlatConnectivity
