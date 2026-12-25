import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_AlgebraicDefs
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Reverse

namespace JointGeometry.GEO02_C05_06_Candidates.Specs

open Polynomial
open scoped BigOperators

/-- The outer variable is eliminated. The inner variable is the result parameter. -/
noncomputable def addSecond (g : ℚ[X]) : ℚ[X][X] :=
  g.eval₂ (C.comp C) (C X - X)

/-- The polynomial expansion of (X^d g(T/X)) in the eliminated variable. -/
noncomputable def mulSecond (g : ℚ[X]) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (g.natDegree + 1),
    monomial (g.natDegree - i) (monomial i (g.coeff i))

noncomputable def addValue (f g : ℚ[X]) : ℚ[X] :=
  (f.map C).resultant (addSecond g) f.natDegree g.natDegree

noncomputable def mulValue (f g : ℚ[X]) : ℚ[X] :=
  (f.map C).resultant (mulSecond g) f.natDegree g.natDegree

noncomputable def negValue (f : ℚ[X]) : ℚ[X] := f.comp (-X)

noncomputable def invValue (f : ℚ[X]) : ℚ[X] := f.reverse

def binaryType := ℚ[X] → ℚ[X] → ℚ[X]
def unaryType := ℚ[X] → ℚ[X]

open JointGeometry.Specs in
def addCorrect : Prop :=
  ∀ (f g : AlgebraicCode) (a b : RealAlgebraic),
    Denotes f a → Denotes g b →
    addValue f.polynomial g.polynomial ≠ 0 ∧
      (addValue f.polynomial g.polynomial).eval₂ (algebraMap ℚ ℝ) ((a : ℝ) + (b : ℝ)) = 0

open JointGeometry.Specs in
def mulCorrect : Prop :=
  ∀ (f g : AlgebraicCode) (a b : RealAlgebraic),
    Denotes f a → Denotes g b →
    mulValue f.polynomial g.polynomial ≠ 0 ∧
      (mulValue f.polynomial g.polynomial).eval₂ (algebraMap ℚ ℝ) ((a : ℝ) * (b : ℝ)) = 0

open JointGeometry.Specs in
def negCorrect : Prop :=
  ∀ (f : AlgebraicCode) (a : RealAlgebraic), Denotes f a →
    negValue f.polynomial ≠ 0 ∧
      (negValue f.polynomial).eval₂ (algebraMap ℚ ℝ) (-(a : ℝ)) = 0

open JointGeometry.Specs in
def invCorrect : Prop :=
  ∀ (f : AlgebraicCode) (a : RealAlgebraic), Denotes f a → (a : ℝ) ≠ 0 →
    invValue f.polynomial ≠ 0 ∧
      (invValue f.polynomial).eval₂ (algebraMap ℚ ℝ) ((a : ℝ)⁻¹) = 0

/-- Coefficient lists in increasing degree, with trailing zeros allowed. -/
noncomputable def decode : List ℚ → ℚ[X]
  | [] => 0
  | c :: cs => C c + X * decode cs

def algorithmsCorrect : Prop :=
  ∃ (add mul : List ℚ → List ℚ → List ℚ) (neg inv : List ℚ → List ℚ),
    (∀ f g, decode (add f g) = addValue (decode f) (decode g)) ∧
    (∀ f g, decode (mul f g) = mulValue (decode f) (decode g)) ∧
    (∀ f, decode (neg f) = negValue (decode f)) ∧
    (∀ f, decode (inv f) = invValue (decode f))

end JointGeometry.GEO02_C05_06_Candidates.Specs
