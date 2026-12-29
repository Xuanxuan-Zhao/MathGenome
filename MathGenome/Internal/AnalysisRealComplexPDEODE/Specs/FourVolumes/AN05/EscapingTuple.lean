import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_POLYHEDRON
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_REDUCTION

namespace FourVolumes.AN05.Expected

/-- First part of the construction in AN-05, proof of Proposition d03:proper.
The norm on Cn is the maximum norm. Sections belong to the original sheaf. -/
def escapingTuple : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) {n : ℕ}, IsStein A → 1 ≤ n →
    DimensionLE A n → ∃ F : Fin n → GlobalHolomorphic A,
      (∀ z : Cn n, IsDiscrete {x : X | tupleValue A F x = z}) ∧
      ∀ R : ℝ, ∀ x : X, IsCompact (connectedComponentIn
        {y : X | ‖tupleValue A F y‖ ≤ R} x)

end FourVolumes.AN05.Expected
