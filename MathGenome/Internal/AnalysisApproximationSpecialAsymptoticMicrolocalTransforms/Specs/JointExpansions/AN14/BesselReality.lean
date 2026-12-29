import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderSeries

namespace JointExpansions.AN14.Specs

def besselReality : Prop :=
  ∀ ν : ℝ, -1 < ν → ∀ z : ℂ, cylinderCore (-1) ν z = 0 →
    z ≠ 0 ∧ z.im = 0 ∧ deriv (cylinderCore (-1) ν) z ≠ 0

end JointExpansions.AN14.Specs
