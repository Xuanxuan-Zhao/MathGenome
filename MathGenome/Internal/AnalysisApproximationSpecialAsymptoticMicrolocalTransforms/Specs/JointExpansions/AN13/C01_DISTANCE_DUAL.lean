import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.Basic

namespace Specs.JointExpansions.AN13

def distanceDual : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (V : Submodule 𝕜 X) (f : X),
    IsGreatest {r : ℝ | ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧
      (∀ v ∈ V, φ v = 0) ∧ ‖φ f‖ = r} (Metric.infDist f (V : Set X)) ∧
    (0 < Metric.infDist f (V : Set X) → ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ = 1 ∧
      (∀ v ∈ V, φ v = 0) ∧ φ f = (Metric.infDist f (V : Set X) : 𝕜)) ∧
    (∀ v ∈ V, f - v ≠ 0 → ∀ φ : X →L[𝕜] 𝕜, ‖φ‖ = 1 →
      (∀ w ∈ V, φ w = 0) → ‖φ (f - v)‖ = ‖f - v‖ → IsBest f (V : Set X) v)

end Specs.JointExpansions.AN13
