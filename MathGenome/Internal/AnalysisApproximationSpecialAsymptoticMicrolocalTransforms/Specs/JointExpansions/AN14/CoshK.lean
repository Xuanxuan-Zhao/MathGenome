import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CoshSolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_SECOND

namespace JointExpansions.AN14.Specs

def besselK_cosh : Prop :=
  ∀ ν z : ℂ, 0 < z.re → besselK ν z = coshSolution ν z

def besselK_pos : Prop :=
  ∀ ν x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ besselK ν x = (y : ℂ)

end JointExpansions.AN14.Specs
