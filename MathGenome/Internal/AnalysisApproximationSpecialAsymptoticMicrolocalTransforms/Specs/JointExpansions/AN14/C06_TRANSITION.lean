import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_FIRST
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryData
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
namespace JointExpansions.AN14.Specs

/-- Both the threshold and the error constant are uniform over the compact set. -/
def compactBesselTransition : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ s ∈ K,
      ‖(((n : ℝ) ^ (1/3 : ℝ) : ℝ) : ℂ) *
          Complex.besselJ n (n + ↑(s * (n : ℝ) ^ (1/3 : ℝ))) -
        (((2 : ℝ) ^ (1/3 : ℝ) : ℝ) : ℂ) *
          AN15.Airy.Ai ↑(-((2 : ℝ) ^ (1/3 : ℝ)) * s)‖ ≤
        C * (n : ℝ) ^ (-(2/3 : ℝ))

end JointExpansions.AN14.Specs
