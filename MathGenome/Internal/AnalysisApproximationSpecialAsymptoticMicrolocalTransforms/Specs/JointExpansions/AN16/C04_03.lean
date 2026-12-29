import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportData

open JointExpansions.AN19 (E)
open scoped ContDiff

namespace JointExpansions.AN16.C04_03.Expected

def smoothSupport : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K → ∀ F : ComplexEuclidean n → ℂ,
    (∃ f : E n → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ K ∧ fourierLaplaceIntegral f = F) ↔
    Differentiable ℂ F ∧ RapidExponentialType K F

end JointExpansions.AN16.C04_03.Expected
