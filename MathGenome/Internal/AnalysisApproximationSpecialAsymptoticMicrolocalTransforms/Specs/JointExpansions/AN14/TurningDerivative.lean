import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryData

open Complex JointExpansions.AN15.Airy
namespace Specs.JointExpansions.AN14
open AN15

/-- Every compact real interval is contained in some [-T,T]. -/
def turningDerivativeType : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ τ : ℝ, |τ| ≤ T →
      let q := (n : ℝ) ^ (1/3 : ℝ)
      let B := fun u : ℝ => (q : ℂ) * besselJ n (n + (u : ℂ) * q)
      DifferentiableAt ℝ B τ ∧
      ‖deriv B τ - (-(besselScale : ℂ)^2 * deriv Ai (-(besselScale : ℂ) * τ))‖ ≤
        C * (n : ℝ) ^ (-(2/3 : ℝ))

end Specs.JointExpansions.AN14
