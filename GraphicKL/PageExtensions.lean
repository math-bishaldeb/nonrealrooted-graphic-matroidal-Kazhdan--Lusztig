import GraphicKL.Mirrored

namespace GraphicKL
namespace PageExtensions

/-- Label the two endpoints of a page by the blocks of the core partition. -/
def options (label : Nat → Nat) (e : Edge) : List Nat :=
  if label e.1 = label e.2 then [label e.1] else [label e.1, label e.2]

/-- One entry for each private page, in the vertex-label order of the graph. -/
def pageEdges (es : List Edge) : List Edge :=
  es.flatMap (fun e => List.replicate (pageCount e) e)

/-- Each entry of the output specifies the block containing each page. All
    core blocks are retained and each page joins an endpoint block. -/
def assignments (label : Nat → Nat) : List Edge → List (List Nat)
  | [] => [[]]
  | e :: es =>
    let tail := assignments label es
    (options label e).flatMap (fun c => tail.map (fun t => c :: t))

private theorem length_flat_options (cs : List Nat) (ts : List (List Nat)) :
    (cs.flatMap (fun c => ts.map (fun t => c :: t))).length = cs.length*ts.length := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.add_mul, Nat.succ_mul, Nat.add_comm]

def crossings (label : Nat → Nat) (es : List Edge) : Nat :=
  (es.filter (fun e => label e.1 != label e.2)).length

theorem assignments_length (label : Nat → Nat) (es : List Edge) :
    (assignments label es).length = 2^(crossings label es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [assignments, length_flat_options, ih]
    by_cases h : label e.1 = label e.2
    · simp [options, crossings, h]
    · simp [options, crossings, h, Nat.pow_succ, Nat.mul_comm]

/-- Count crossings using the 496 core pairs, without constructing assignments. -/
def weightedCrossings (label : Nat → Nat) (es : List Edge) : Nat :=
  (es.map (fun e => if label e.1 = label e.2 then 0 else pageCount e)).sum

private theorem replicate_crossings (label : Nat → Nat) (e : Edge) (n : Nat) :
    crossings label (List.replicate n e) =
      if label e.1 = label e.2 then 0 else n := by
  induction n with
  | zero => simp [crossings]
  | succ n ih =>
    by_cases h : label e.1 = label e.2 <;>
      simp [List.replicate_succ, crossings, h] at ih ⊢ <;> omega

theorem compressed_crossings (label : Nat → Nat) (es : List Edge) :
    crossings label (pageEdges es) = weightedCrossings label es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change crossings label (List.replicate (pageCount e) e ++ pageEdges es) = _
    have happ (u v : List Edge) :
        crossings label (u++v) = crossings label u + crossings label v := by
      simp [crossings, List.filter_append]
    rw [happ, replicate_crossings, ih]
    simp [weightedCrossings]

def row (u : Nat) := u/8
def column (u : Nat) := u%8

set_option maxRecDepth 10000 in
theorem leading_crossing_counts :
    weightedCrossings row corePairs = 96768 ∧
    weightedCrossings column corePairs = 100352 := by decide

theorem leading_assignment_counts :
    (assignments row (pageEdges corePairs)).length = extensions 112 ∧
    (assignments column (pageEdges corePairs)).length = extensions 0 := by
  rw [assignments_length, assignments_length, compressed_crossings,
    compressed_crossings, leading_crossing_counts.1, leading_crossing_counts.2]
  exact ⟨rfl,rfl⟩

end PageExtensions
end GraphicKL
