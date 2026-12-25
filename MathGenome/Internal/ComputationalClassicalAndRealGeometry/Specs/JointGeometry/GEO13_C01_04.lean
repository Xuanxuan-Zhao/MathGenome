import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RootCounts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SignSamples
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BranchArithmetic

namespace Specs.JointGeometry.GEO13_C01_04

open Polynomial
open Specs.JointGeometry.GEO13_RootCounts
open Specs.JointGeometry.GEO13_BranchArithmetic (PolynomialTree)
open JointGeometry.SignMatrix.Specs (SignVector)

universe u

/-- The coefficients of each polynomial are supplied in a block through its
degree bound, including the constant coefficient. -/
abbrev signInputCount (bounds : List ℕ) : ℕ :=
  coefficientCount 0 bounds.get

abbrev SignTreeGenerator :=
  (bounds : List ℕ) → PolynomialTree (signInputCount bounds) (Finset (SignVector bounds.length))

def signTreeGeneratorCorrect (generate : SignTreeGenerator) : Prop :=
  ∀ (bounds : List ℕ) {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] (p : Fin bounds.length → R[X]),
    (∀ j, (p j).natDegree ≤ bounds.get j) →
      ∀ σ : SignVector bounds.length,
        σ ∈ ((generate bounds).denote.eval (rootCountCoefficients 0 bounds.get 0 p)) ↔
          ∃ x : R, jointSign p x = σ

/-- The same generator and the same integer-polynomial tests work over every
real closed field. Its outputs are finite sets of jointly realized signs. -/
def finiteSignTestsStatement : Prop :=
  ∃ generate : SignTreeGenerator, signTreeGeneratorCorrect.{u} generate

end Specs.JointGeometry.GEO13_C01_04
