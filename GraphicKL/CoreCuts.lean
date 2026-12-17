import GraphicKL.Lifting

namespace GraphicKL.CoreCuts
open PartitionSums PageExtensions

private abbrev Triangle := Nat × Nat × Nat

private def triangles : List Triangle :=
  [(0,9,18),(0,10,17),(0,11,20),(0,12,19),(0,13,22),(0,14,21),(0,15,25),
   (0,23,26),(1,8,18),(1,10,16),(1,11,21),(1,12,22),(1,13,19),(1,14,20),
   (1,15,24),(1,23,27),(2,8,17),(2,9,16),(2,11,22),(2,12,21),(2,13,20),
   (2,14,19),(2,15,27),(2,23,24),(3,8,20),(3,9,21),(3,10,22)]

private def atIndex (n : Nat) : Triangle := triangles[n]?.getD (0,0,0)
private def edges (t : Triangle) : List Edge :=
  [(t.1,t.2.1),(t.1,t.2.2),(t.2.1,t.2.2)]

private theorem core_edge {e : Edge} (ordered : e.1 < e.2) (upper : e.2 < 32) :
    e ∈ corePairs := by
  rcases e with ⟨u, v⟩
  simp only [corePairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  exact ⟨u, Nat.lt_trans ordered upper, v, ⟨upper, ordered⟩, rfl⟩

private def validTriangle (t : Triangle) : Bool :=
  ((t.1.blt 32 && t.2.1.blt 32) && t.2.2.blt 32) &&
    (edges t).all (fun e => (e.1.blt e.2 && e.2.blt 32) && (pageCount e == 288))

private def disjointAt (i j : Nat) : Bool :=
  (i == j) || (edges (atIndex i)).all (fun e => !((edges (atIndex j)).contains e))

section

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem triangles_valid :
    (List.range 27).all (fun i => validTriangle (atIndex i)) = true := by
  rfl'

private theorem triangles_disjoint :
    (List.range 27).all (fun i => (List.range 27).all (disjointAt i)) = true := by
  rfl'

private theorem selected_mass : mass (fun _ => 288) (List.range 27) = 7776 := by
  rfl'

end

private def pick (f : Nat → Nat) (t : Triangle) : Edge :=
  if f t.1 = f t.2.1 then (t.1,t.2.1) else
  if f t.1 = f t.2.2 then (t.1,t.2.2) else (t.2.1,t.2.2)

private theorem pick_mem (f : Nat → Nat) (t : Triangle) :
    pick f t ∈ edges t := by
  by_cases ab : f t.1 = f t.2.1
  · simp only [pick, ite_eq_left ab]
    simp [edges]
  · by_cases ac : f t.1 = f t.2.2
    · simp only [pick, ite_eq_right ab, ite_eq_left ac]
      simp [edges]
    · simp only [pick, ite_eq_right ab, ite_eq_right ac]
      simp [edges]

private theorem zero_or_one {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    have hn : n < 1 := Nat.lt_of_succ_lt_succ h
    have hz : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    exact Or.inr (congrArg Nat.succ hz)

private theorem pick_mono (f : Nat → Nat) (t : Triangle)
    (a : f t.1 < 2) (b : f t.2.1 < 2) (c : f t.2.2 < 2) :
    f (pick f t).1 = f (pick f t).2 := by
  by_cases ab : f t.1 = f t.2.1
  · simpa only [pick, ite_eq_left ab] using ab
  · by_cases ac : f t.1 = f t.2.2
    · simpa only [pick, ite_eq_right ab, ite_eq_left ac] using ac
    · have bc : f t.2.1 = f t.2.2 := by
        rcases zero_or_one a with ha | ha <;>
          rcases zero_or_one b with hb | hb <;>
          rcases zero_or_one c with hc | hc <;>
          simp_all
      simpa only [pick, ite_eq_right ab, ite_eq_right ac] using bc

def uncut (f : Nat → Nat) (e : Edge) : Nat :=
  if f e.1 = f e.2 then pageCount e else 0

theorem complementary (f : Nat → Nat) (es : List Edge) :
    mass (uncut f) es + weightedCrossings f es = pageTotal es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (uncut f e + mass (uncut f) es) +
      ((if f e.1 = f e.2 then 0 else pageCount e) + weightedCrossings f es) =
      pageCount e + pageTotal es
    by_cases h : f e.1 = f e.2
    · simp only [uncut, ite_eq_left h, Nat.zero_add, Nat.add_assoc, ih]
    · simp only [uncut, ite_eq_right h, Nat.zero_add]
      rw [← ih]
      ac_rfl

/-- An edge-disjoint triangle certificate for the coarse two-block loss.
    Each of the 27 triangles forces one monochromatic edge with 288 pages. -/
theorem binary_cut (f : Nat → Nat) (h : ∀ i < 32, f i < 2) :
    weightedCrossings f corePairs ≤ 32*(3136-240) := by
  let F := fun i => pick f (atIndex i)
  have good (i : Nat) (hi : i ∈ List.range 27) :
      F i ∈ corePairs ∧ uncut f (F i) = 288 := by
    have facts := List.all_eq_true.mp triangles_valid i hi
    simp only [validTriangle, Bool.and_eq_true, Nat.blt_eq] at facts
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, validEdges⟩ := facts
    have edgeFacts := List.all_eq_true.mp validEdges (F i) (pick_mem f (atIndex i))
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq_true_eq] at edgeFacts
    obtain ⟨⟨ordered, upper⟩, pages⟩ := edgeFacts
    have mono : f (F i).1 = f (F i).2 :=
      pick_mono f (atIndex i) (h _ ha) (h _ hb) (h _ hc)
    exact ⟨core_edge ordered upper, by simpa only [uncut, ite_eq_left mono] using pages⟩
  have inj (i : Nat) (hi : i ∈ List.range 27) (j : Nat) (hj : j ∈ List.range 27)
      (eq : F i = F j) : i = j := by
    by_cases ne : i = j
    · exact ne
    · have row := List.all_eq_true.mp triangles_disjoint i hi
      have dis := List.all_eq_true.mp row j hj
      have apart : (i == j) = false := by simp [ne]
      have disEdges : (edges (atIndex i)).all
          (fun e => !((edges (atIndex j)).contains e)) = true := by
        simpa only [disjointAt, apart, Bool.false_or] using dis
      have absent := List.all_eq_true.mp disEdges (F i) (pick_mem f (atIndex i))
      have mem : F i ∈ edges (atIndex j) := eq.symm ▸ pick_mem f (atIndex j)
      have present : (edges (atIndex j)).contains (F i) = true := by simpa using mem
      simp at absent
      exact False.elim (absent mem)
  have bound := Lifting.mass_inj (List.range 27) corePairs F (uncut f) List.nodup_range
    (fun i hi => (good i hi).1) inj
  have eq : mass (fun i => uncut f (F i)) (List.range 27) =
      mass (fun _ => 288) (List.range 27) := mass_congr (fun i hi => (good i hi).2)
  rw [eq] at bound
  have sum := complementary f corePairs
  rw [selected_mass] at bound
  rw [construction_numbers.2] at sum
  have upper : 7776 + weightedCrossings f corePairs ≤ 100352 := by
    rw [← sum]
    exact Nat.add_le_add_right bound _
  have numeric : 100352 ≤ 7776 + 32*(3136-240) := by simp
  exact Nat.le_of_add_le_add_left (Nat.le_trans upper numeric)

end GraphicKL.CoreCuts
