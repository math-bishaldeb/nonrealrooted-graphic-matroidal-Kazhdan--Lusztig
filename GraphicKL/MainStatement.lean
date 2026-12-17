import GraphicKL.FiniteCounts
import GraphicKL.Width

namespace GraphicKL

/-- Rational Cartesian coordinates. A Cauchy sequence in these coordinates
    represents a point of the complex plane by metric completion. -/
structure QComplex where
  re : Rat
  im : Rat

def QComplex.mul (z w : QComplex) : QComplex :=
  ⟨z.re*w.re-z.im*w.im, z.re*w.im+z.im*w.re⟩

def QComplex.addNat (z : QComplex) (n : Nat) : QComplex :=
  ⟨z.re + (n : Rat), z.im⟩

def QComplex.addScalar (z : QComplex) (c : Rat) : QComplex :=
  ⟨z.re + c, z.im⟩

/-- A finite polynomial, stored in ascending degree with rational coefficients. -/
structure RootPolynomial where
  length : Nat
  coeff : Nat → Rat

def RootPolynomial.eval (p : RootPolynomial) (z : QComplex) : QComplex :=
  (List.range p.length).foldr (fun i acc => (z.mul acc).addScalar (p.coeff i)) ⟨0,0⟩

def naturalRootPolynomial (g : Graph) : RootPolynomial :=
  ⟨g.order+1, fun i => (klCoeff g i : Rat)⟩

def precision (k : Nat) : Rat := 1 / ((2 : Rat)^k)

def Near (x y e : Rat) : Prop := -e ≤ x-y ∧ x-y ≤ e

def ComplexCauchy (z : Nat → QComplex) : Prop :=
  ∀ k, ∃ N, ∀ n m, N ≤ n → N ≤ m →
    Near (z n).re (z m).re (precision k) ∧ Near (z n).im (z m).im (precision k)

/-- The list runs upward in degree. foldr implements Horner evaluation. -/
def evalKL (g : Graph) (z : QComplex) : QComplex :=
  (List.range (g.order+1)).foldr
    (fun i acc => (z.mul acc).addNat (klCoeff g i)) ⟨0,0⟩

def LimitIsRoot (g : Graph) (z : Nat → QComplex) : Prop :=
  ∀ k, ∃ N, ∀ n, N ≤ n →
    Near (evalKL g (z n)).re 0 (precision k) ∧
    Near (evalKL g (z n)).im 0 (precision k)

/-- A fixed positive margin ensures strict inequalities after taking limits.
    This says 2^1792 sqrt(735) Im(root) differs from 1 by less than 2^-62,
    with positive imaginary part. Squaring avoids introducing irrational
    constants into a rational completion model. -/
def UpperBand (z : Nat → QComplex) : Prop :=
  ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n, N ≤ n →
    let y := (z n).im
    let scaledSquare := (735 : Rat)*((2 : Rat)^1792*y)^2
    0 < y ∧ (1 - precision 62)^2 + δ ≤ scaledSquare ∧
      scaledSquare ≤ (1 + precision 62)^2 - δ

def conjugateSeq (z : Nat → QComplex) (n : Nat) : QComplex :=
  ⟨(z n).re,-(z n).im⟩

def HasLocatedConjugatePair (g : Graph) : Prop :=
  ∃ z : Nat → QComplex, ComplexCauchy z ∧ UpperBand z ∧
    LimitIsRoot g z ∧ LimitIsRoot g (conjugateSeq z)

def QComplex.conj (z : QComplex) : QComplex := ⟨z.re, -z.im⟩

def RootPolynomial.LimitIsRoot (p : RootPolynomial) (z : Nat → QComplex) : Prop :=
  ∀ k, ∃ N, ∀ n, N ≤ n → Near (p.eval (z n)).re 0 (precision k) ∧
    Near (p.eval (z n)).im 0 (precision k)

def RootPolynomial.HasLocatedPair (p : RootPolynomial) : Prop :=
  ∃ z : Nat → QComplex, ComplexCauchy z ∧ UpperBand z ∧
    p.LimitIsRoot z ∧ p.LimitIsRoot (conjugateSeq z)

private theorem scalar_horner_conj (xs : List Nat) (a : Nat → Rat) (z : QComplex) :
    xs.foldr (fun i acc => (z.conj.mul acc).addScalar (a i)) ⟨0,0⟩ =
      (xs.foldr (fun i acc => (z.mul acc).addScalar (a i)) ⟨0,0⟩).conj := by
  induction xs with
  | nil => simp [QComplex.conj]
  | cons i xs ih =>
    simp only [List.foldr_cons, ih]
    simp [QComplex.conj, QComplex.mul, QComplex.addScalar] <;> congr 1 <;> grind

private theorem near_neg_zero {x e : Rat} (h : Near x 0 e) : Near (-x) 0 e := by
  unfold Near at *
  grind

theorem RootPolynomial.conjugate_is_root {g : RootPolynomial} {z : Nat → QComplex}
    (root : g.LimitIsRoot z) : g.LimitIsRoot (conjugateSeq z) := by
  intro k
  obtain ⟨N, hN⟩ := root k
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hr, hi⟩ := hN n hn
  have he : g.eval (conjugateSeq z n) = (g.eval (z n)).conj :=
    scalar_horner_conj _ _ _
  rw [he]
  exact ⟨hr, near_neg_zero hi⟩

theorem conjugate_is_root {g : Graph} {z : Nat → QComplex}
    (h : LimitIsRoot g z) : LimitIsRoot g (conjugateSeq z) :=
  RootPolynomial.conjugate_is_root (g := naturalRootPolynomial g) h

/-- The manuscript's concrete assertion, with coefficient non-log-concavity
    included. The source provides a reduction below, not an unconditional
    inhabitant of this proposition. -/
def MainStatement : Prop :=
  witness.order = 100384 ∧ edgeList.length = 201200 ∧ HasWidth31 witness ∧
    ¬ LogConcave (klCoeff witness) ∧ HasLocatedConjugatePair witness

theorem main_of_remaining_obligations
    (flatBounds : FlatBounds (klCoeff witness))
    (z : Nat → QComplex) (cauchy : ComplexCauchy z) (band : UpperBand z)
    (upperRoot : LimitIsRoot witness z) : MainStatement :=
  ⟨order_eq, edge_count_eq, width31, not_logConcave_of_flatBounds flatBounds,
    z, cauchy, band, upperRoot, conjugate_is_root upperRoot⟩

end GraphicKL
