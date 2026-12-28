import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Ch06.EqualityChart
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace FourVolumeAnalysis.AN17.Specs

/-- Tangent directions to a regular equality level, including zero constraints. -/
def tangentCurveType : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {k : ℕ} {U : Set X} {G : X → EuclideanSpace ℝ (Fin k)} {u : X},
    IsOpen U → u ∈ U → ContDiffOn ℝ 1 G U → G u = 0 →
    Function.Surjective (fderiv ℝ G u) →
    ∃ R : EuclideanSpace ℝ (Fin k) →L[ℝ] X,
      (fderiv ℝ G u).comp R = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) ∧
      VariationalNotes.Ch06.EqualityChart.Specs.FeasibleCurves (fderiv ℝ G u) 1 U G u

end FourVolumeAnalysis.AN17.Specs
