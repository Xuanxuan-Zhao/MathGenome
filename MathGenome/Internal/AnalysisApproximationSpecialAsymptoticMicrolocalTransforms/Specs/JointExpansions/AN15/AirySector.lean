import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryVertical

open Complex
open scoped Real
namespace JointExpansions.AN15.Airy.Expected

def Ai_sector : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < π →
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z : ℂ, |z.arg| ≤ π - δ → R ≤ ‖z‖ →
      ∃ e d : ℂ, ‖e‖ ≤ C * ‖z‖ ^ (-(3/2) : ℝ) ∧ ‖d‖ ≤ C * ‖z‖ ^ (-(3/2) : ℝ) ∧
        Ai z = z ^ (-(1/4) : ℂ) / (2 * Real.sqrt π) *
          exp (-2 * z ^ (3/2 : ℂ) / 3) * (1 + e) ∧
        deriv Ai z = -z ^ (1/4 : ℂ) / (2 * Real.sqrt π) *
          exp (-2 * z ^ (3/2 : ℂ) / 3) * (1 + d)

end JointExpansions.AN15.Airy.Expected
