import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FarI
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FarHankel

namespace JointExpansions.AN14.Specs

/-- Uniform fixed-order expansions with the common coefficients farA.
The Hankel estimate includes the real and imaginary part formulas. -/
def cylinder_far : Prop :=
  (∀ ν : ℝ, farA ν 0 = 1) ∧ besselK_far ∧ besselI_far ∧ hankelH1_far

end JointExpansions.AN14.Specs
