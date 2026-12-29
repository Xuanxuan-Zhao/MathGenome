import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ThetaSeries

namespace JointExpansions.AN14.Specs

def thetaAddition : Prop :=
  ∀ τ : ℂ, 0 < τ.im → ∀ x y : ℂ,
    theta1 τ (x + y) * theta1 τ (x - y) * theta4 τ 0 ^ 2 =
      theta1 τ x ^ 2 * theta4 τ y ^ 2 - theta4 τ x ^ 2 * theta1 τ y ^ 2

end JointExpansions.AN14.Specs
