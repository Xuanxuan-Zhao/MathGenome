import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.VerticalIntegral

noncomputable section

namespace JointExpansions.AN16

/-- Normalized upward vertical integral. As for the Bochner integral, users
must establish integrability separately to infer absolute convergence. -/
def verticalIntegral (c : ℝ) (H : ℂ → ℂ) : ℂ :=
  Specs.JointExpansions.AN16.verticalIntegral c H

/-- The normalized integral restricted to imaginary parts in [-R, R]. -/
def truncatedVerticalIntegral (c R : ℝ) (H : ℂ → ℂ) : ℂ :=
  Specs.JointExpansions.AN16.truncatedVerticalIntegral c R H

end JointExpansions.AN16
