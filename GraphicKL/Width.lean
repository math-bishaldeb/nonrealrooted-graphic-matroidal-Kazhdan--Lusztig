import GraphicKL.Graph

namespace GraphicKL

private def key (x : Nat) := if x < 32 then 100384 + x else x

private theorem key_injective (x y : Nat) (hx : x < witness.order)
    (hy : y < witness.order) (h : key x = key y) : x = y := by
  rw [order_eq] at hx hy
  unfold key at h
  split at h <;> split at h <;> omega

private theorem coreEdge {x y : Nat} (hx : x < 32) (hy : y < 32)
    (hxy : x ≠ y) : witness.adj x y = true := by
  simp [witness, hx, hy, hxy]

private theorem symmetry (x y : Nat) : witness.adj x y = witness.adj y x := by
  by_cases hx : x < 32 <;> by_cases hy : y < 32 <;>
    simp only [witness, hx, hy, ite_true, ite_false]
  by_cases hxy : x = y
  · subst y
    rfl
  · have beqFalse (a b : Nat) (hab : a ≠ b) : (a == b) = false := by
      cases h : (a == b) with
      | false => rfl
      | true => exact False.elim (hab (eq_of_beq h))
    change (!(x == y)) = (!(y == x))
    rw [beqFalse x y hxy, beqFalse y x (Ne.symm hxy)]

private theorem later_is_core (x y : Nat) (hy : y < witness.order)
    (h : key x < key y) (adj : witness.adj x y = true) : y < 32 := by
  rw [order_eq] at hy
  by_cases cy : y < 32
  · exact cy
  · by_cases cx : x < 32
    · simp [key, cx, cy] at h
      omega
    · simp [witness, cx, cy] at adj

private theorem no_three_spokes {a b c v : Nat}
    (hab : a < b) (hbc : b < c)
    (ha : isSpoke a v = true) (hb : isSpoke b v = true)
    (hc : isSpoke c v = true) : False := by
  unfold isSpoke at ha hb hc
  cases h : pageEnds corePairs (v-32) with
  | none => simp [h] at ha
  | some e =>
    simp [h] at ha hb hc
    omega

private theorem no_large_clique : ¬ HasClique witness.order witness.adj 33 := by
  rintro ⟨f, _, pairs⟩
  have grows : ∀ i, i < 33 → i ≤ f i := by
    intro i
    induction i with
    | zero => intro; omega
    | succ i ih =>
      intro h
      have hprev := ih (by omega)
      have hstep := (pairs i (i+1) (by omega) h).1
      omega
  have hv : ¬ f 32 < 32 := by have := grows 32 (by decide); omega
  have spoke : ∀ i, i < 32 → isSpoke (f i) (f 32) = true := by
    intro i hi
    have e := (pairs i 32 hi (by decide)).2
    by_cases c : f i < 32
    · simpa [witness, c, hv] using e
    · simp [witness, c, hv] at e
  exact no_three_spokes (pairs 0 1 (by decide) (by decide)).1
    (pairs 1 2 (by decide) (by decide)).1
    (spoke 0 (by decide)) (spoke 1 (by decide)) (spoke 2 (by decide))

theorem width31 : HasWidth31 witness := by
  constructor
  · refine ⟨witness.adj, key, ?_, ?_, ?_, ?_, ?_, no_large_clique⟩
    · intro x _
      by_cases h : x < 32 <;> simp [witness, h]
    · intro x _ y _; exact symmetry x y
    · intro _ _ _ _ h; exact h
    · intro x hx y hy; exact key_injective x y hx hy
    · intro x _ y hy z hz hne hxy hxz e₁ e₂
      exact coreEdge (later_is_core x y hy hxy e₁) (later_is_core x z hz hxz e₂) hne
  · rintro ⟨adj, _, _, _, extendsEdges, _, _, excludes⟩
    apply excludes
    refine ⟨id, ?_, ?_⟩
    · intro i hi
      rw [order_eq]
      change i < 100384
      omega
    · intro i j hij hj
      change i < j ∧ adj i j = true
      have hj' : j < 32 := hj
      have hi' : i < 32 := by omega
      constructor
      · exact hij
      · apply extendsEdges i (by rw [order_eq]; omega) j (by rw [order_eq]; omega)
        exact coreEdge hi' hj' (by omega)

end GraphicKL
