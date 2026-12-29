import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryData

open Filter JointExpansions.AN15
namespace Specs.JointExpansions.AN15

/-- Symmetric compact intervals exhaust the bounded real parameter sets.
The function besselJ is the factorial series in BesselSeries. -/
def besselTransition : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ τ : ℝ, |τ| ≤ T →
      ‖(((n : ℝ) ^ (1/3 : ℝ) : ℝ) : ℂ) *
          besselJ n (n + ↑(τ * (n : ℝ) ^ (1/3 : ℝ))) -
        (besselScale : ℂ) * Airy.Ai ↑(-besselScale * τ)‖ ≤
          C * (n : ℝ) ^ (-(2/3 : ℝ))

end Specs.JointExpansions.AN15
