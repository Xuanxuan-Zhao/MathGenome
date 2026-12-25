import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF
import Mathlib.Basic.Sign.Defs
import Mathlib.RingTheory.Polynomial.Radical

open scoped BigOperators
open Polynomial SignType

namespace Specs.JointGeometry.GEO13_SignSamples

universe u

noncomputable section

variable {R : Type u} [Field R]

/-- The product with identically zero entries omitted, including the empty product. -/
def nonzeroProduct {n : ℕ} (p : Fin n → R[X]) : R[X] := by
  classical
  exact ∏ j ∈ Finset.univ.filter (fun j => p j ≠ 0), p j

/-- The monic squarefree part, including the value one for a constant product. -/
def samplePolynomial {n : ℕ} (p : Fin n → R[X]) : R[X] := by
  classical
  exact normalize (UniqueFactorizationMonoid.radical (nonzeroProduct p))

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The signs at the positive and negative ends, respectively. -/
def positiveEndSign (p : R[X]) : SignType := sign p.leadingCoeff

def negativeEndSign (p : R[X]) : SignType :=
  sign ((-1 : R) ^ p.natDegree * p.leadingCoeff)

/-- A strict bound for the leading term to determine the sign at both ends. -/
def endBound (p : R[X]) : R :=
  1 + ∑ j ∈ Finset.range p.natDegree, |p.coeff j / p.leadingCoeff|

def endSignsStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : R[X]) (x : R),
    (endBound p < x → sign (p.eval x) = positiveEndSign p) ∧
    (x < -endBound p → sign (p.eval x) = negativeEndSign p)

def samplePolynomialStatement : Prop :=
  ∀ {R : Type u} [Field R] {n : ℕ} (p : Fin n → R[X]),
    nonzeroProduct p ≠ 0 ∧ (samplePolynomial p).Monic ∧ Squarefree (samplePolynomial p) ∧
    samplePolynomial p ∣ nonzeroProduct p ∧
    ∃ k : ℕ, nonzeroProduct p ∣ samplePolynomial p ^ k

/-- Exactly the root, derivative-root, and two end sign vectors are realized.
The original indexing is retained, so discarded entries are always zero. -/
def signSamplesStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n : ℕ} (p : Fin n → R[X]) (σ : Fin n → SignType),
    (∃ x : R, ∀ j, sign ((p j).eval x) = σ j) ↔
      (∃ x : R, (samplePolynomial p).IsRoot x ∧ ∀ j, sign ((p j).eval x) = σ j) ∨
      (0 < (samplePolynomial p).derivative.natDegree ∧
        ∃ x : R, (samplePolynomial p).derivative.IsRoot x ∧
          ∀ j, sign ((p j).eval x) = σ j) ∨
      (∀ j, positiveEndSign (p j) = σ j) ∨ (∀ j, negativeEndSign (p j) = σ j)

end

end Specs.JointGeometry.GEO13_SignSamples
