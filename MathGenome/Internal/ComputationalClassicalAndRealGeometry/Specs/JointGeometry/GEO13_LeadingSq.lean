import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Admissible
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic

namespace Specs.JointGeometry.GEO13

open scoped BigOperators

abbrev SqPolynomial (n : ℕ) := MvPolynomial (Fin n) (ZMod 2)

/-- Introduce a marker (T) for the degree increment in the total square. -/
noncomputable def totalSquare {n : ℕ} :
    SqPolynomial n →+* Polynomial (SqPolynomial n) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun x => Polynomial.C (MvPolynomial.X x) +
      Polynomial.C (MvPolynomial.X x ^ 2) * Polynomial.X)

noncomputable def square {n : ℕ} (s : ℕ) (p : SqPolynomial n) : SqPolynomial n :=
  (totalSquare p).coeff s

/-- The rightmost square in the written composition acts first. -/
noncomputable def squareOnProduct (n : ℕ) (i : AdmissibleSequence) : SqPolynomial n :=
  i.val.foldr square (∏ x : Fin n, MvPolynomial.X x)

/-- Strict lexicographic comparison, with the first variable most significant. -/
def exponentLexLT {n : ℕ} (d e : Fin n →₀ ℕ) : Prop :=
  ∃ x : Fin n, (∀ y < x, d y = e y) ∧ d x < e x

noncomputable def differenceTail (i : AdmissibleSequence) (j : ℕ) : ℕ :=
  (differences i).sum (fun k a => if j ≤ k then a else 0)

/-- The first `differenceTail i j` variables have exponent at least
(2^{j+1}). All exponents are powers of two, with height zero for the
variables outside the positive-height blocks. -/
def LeadingSqBlockPattern {n : ℕ} (i : AdmissibleSequence) (d : Fin n →₀ ℕ) : Prop :=
  ∀ x : Fin n, (∃ h : ℕ, d x = 2 ^ h) ∧
    ∀ j : ℕ, (2 ^ (j + 1) ≤ d x ↔ x.val < differenceTail i j)

/-- A leading monomial with coefficient one, in the indicated block order. -/
def LeadingSqMonomial {n : ℕ} (i : AdmissibleSequence) (d : Fin n →₀ ℕ) : Prop :=
  LeadingSqBlockPattern i d ∧ (squareOnProduct n i).coeff d = 1 ∧
    ∀ e : Fin n →₀ ℕ, (squareOnProduct n i).coeff e ≠ 0 →
      e = d ∨ exponentLexLT e d

def AdmissibleSquareLeadingMonomial : Prop :=
  ∀ (n : ℕ) (i : AdmissibleSequence), weight i ≤ n →
    ∃ d : Fin n →₀ ℕ, LeadingSqMonomial i d

def AdmissibleSquareLeadingMonomialsDistinct : Prop :=
  ∀ (n q : ℕ) (i i' : AdmissibleSequence), q ≤ n →
    weight i = q → weight i' = q →
    ∀ d d' : Fin n →₀ ℕ, LeadingSqMonomial i d → LeadingSqMonomial i' d' →
      i ≠ i' → d ≠ d'

end Specs.JointGeometry.GEO13
