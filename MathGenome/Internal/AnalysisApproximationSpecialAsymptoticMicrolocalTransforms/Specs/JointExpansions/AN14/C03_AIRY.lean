import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeriesData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryData
import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory Complex
namespace JointExpansions.AN14.Expected
open JointExpansions.AN15.Airy

/-- Parameterizing both rays by increasing radius reverses the lower ray. -/
def airyNormalization : Prop :=
  (∀ z : ℂ,
    IntegrableOn (fun r : ℝ => uPlus * kernel (r * uPlus) z) (Set.Ioi 0) ∧
    IntegrableOn (fun r : ℝ => uMinus * kernel (r * uMinus) z) (Set.Ioi 0) ∧
    Ai z = ((∫ r : ℝ in Set.Ioi 0, uPlus * kernel (r * uPlus) z) -
            (∫ r : ℝ in Set.Ioi 0, uMinus * kernel (r * uMinus) z)) /
          (2 * Real.pi * I)) ∧
  (∀ z : ℂ, Bi z = exp (-I * Real.pi / 6) * Ai (omega ^ 2 * z) +
                    exp (I * Real.pi / 6) * Ai (omega * z)) ∧
  (Differentiable ℂ Ai ∧ ∀ z : ℂ, deriv (deriv Ai) z = z * Ai z) ∧
  (Differentiable ℂ Bi ∧ ∀ z : ℂ, deriv (deriv Bi) z = z * Bi z) ∧
  ∀ z : ℂ, wronskian Ai Bi z = 1 / Real.pi

end JointExpansions.AN14.Expected
