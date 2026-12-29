import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RadonData

open JointExpansions.AN19
namespace JointExpansions.AN16.TiltMoments.Expected

/-- Smooth compact case of AN16-C04-04, in the surface integral normalization. -/
def support : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {K : Set (E n)}, IsSupportSet K →
    ∀ f : E n → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∀ ω : Direction n, tsupport (R f ω) ⊆ supportInterval K ω.val) →
      ∀ x, x ∉ K → f x = 0

end JointExpansions.AN16.TiltMoments.Expected
