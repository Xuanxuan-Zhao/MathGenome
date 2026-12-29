import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EllipticData

namespace Specs.JointExpansions.AN14.Legendre

def complementaryRelation : Prop := ∀ m : ℝ, 0 < m → m < 1 →
  K m * completeE (1-m) + completeE m * K (1-m) - K m * K (1-m) = Real.pi / 2

end Specs.JointExpansions.AN14.Legendre
