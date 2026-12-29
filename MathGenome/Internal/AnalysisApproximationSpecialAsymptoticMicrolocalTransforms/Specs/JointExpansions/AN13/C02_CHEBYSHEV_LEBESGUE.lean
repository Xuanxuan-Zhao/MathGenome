import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_LEBESGUE
import MathGenome.Internal.NumericalAnalysis.Specs.NumAnalysis206.Approximation.ChebyshevLebesgue

namespace JointExpansions.AN13.Expected
open Specs.NumAnalysis206.Approximation.ChebyshevLebesgue

/-- The number of roots is m = n+1. The constants are uniform in n and the interval. -/
def chebyshevLebesgue : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (K : Type*) [RCLike K] (n : ℕ),
    let L := 1 + Real.log (n + 1)
    c * L ≤ ‖interpolationCLM K (standardNodesValue n)‖ ∧
    ‖interpolationCLM K (standardNodesValue n)‖ ≤ C * L ∧
    ∀ (a b : ℝ) (hab : a < b),
      c * L ≤ ‖interpolationCLM K (affineNodesValue a b hab n)‖ ∧
      ‖interpolationCLM K (affineNodesValue a b hab n)‖ ≤ C * L

end JointExpansions.AN13.Expected
