import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Projection

namespace Specs.JointExpansions.AN13

universe u v

def projectionBound : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (V : Submodule 𝕜 X) (P : X →L[𝕜] X), LinearMap.IsProj V P →
    ∀ f : X, ‖f - P f‖ ≤ (1 + ‖P‖) * Metric.infDist f (V : Set X)

end Specs.JointExpansions.AN13
