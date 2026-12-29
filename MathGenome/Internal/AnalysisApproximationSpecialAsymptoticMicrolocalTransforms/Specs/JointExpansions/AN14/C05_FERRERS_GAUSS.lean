import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FerrersEquation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_ASSOCIATED_LEGENDRE

namespace JointExpansions.AN14.Specs

def ferrersGauss : Prop :=
  ferrersP_series ∧ ferrersP_holomorphic ∧ ferrersP_equation ∧
  ∀ n m : ℕ, m ≤ n → ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
    ferrersP n m x = (_root_.Specs.JointExpansions.AN14.associatedLegendre n m x : ℂ) ∧
    ferrersP n (-(m : ℂ)) x =
      (-1 : ℂ)^m * (n-m).factorial / (n+m).factorial * ferrersP n m x

end JointExpansions.AN14.Specs
