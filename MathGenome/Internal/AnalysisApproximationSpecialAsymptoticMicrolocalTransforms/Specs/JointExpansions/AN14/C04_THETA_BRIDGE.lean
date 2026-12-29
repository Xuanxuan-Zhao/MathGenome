import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiTheta
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ThetaWeierstrass

open Complex Set Specs.JointExpansions.AN14.Legendre
namespace JointExpansions.AN14.Specs

def thetaModuli : Prop :=
  ∀ m ∈ Ioo (0 : ℝ) 1,
    let τ := (2 * I * K (1-m)) / (2 * (K m : ℂ))
    (m : ℂ) = theta2 τ 0 ^ 4 / theta3 τ 0 ^ 4 ∧
    1 - (m : ℂ) = theta4 τ 0 ^ 4 / theta3 τ 0 ^ 4

def thetaBridge : Prop :=
  _root_.Specs.JointExpansions.AN14.jacobiTheta ∧ thetaModuli ∧ thetaWeierstrass

end JointExpansions.AN14.Specs
