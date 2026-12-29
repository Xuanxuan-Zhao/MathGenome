import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EulerGaussIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GaussEndpoint

namespace JointExpansions.AN14.Specs

def gaussEulerIntegralAndValue : Prop := gaussF_euler ∧ gaussEndpoint

def gaussF_pfaff : Prop :=
  ∀ a b c : ℂ, allowed c → ∀ z ∈ gaussDomain,
    gaussF a b c z = (1-z) ^ (-a) * gaussF a (c-b) c (z/(z-1))

def gaussF_eulerTransform : Prop :=
  ∀ a b c : ℂ, allowed c → ∀ z ∈ gaussDomain,
    gaussF a b c z = (1-z) ^ (c-a-b) * gaussF (c-a) (c-b) c z

end JointExpansions.AN14.Specs
