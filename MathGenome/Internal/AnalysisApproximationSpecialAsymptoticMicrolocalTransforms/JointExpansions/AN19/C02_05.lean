import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.UniformMapping

namespace JointExpansions.AN19.C02_05

/-- Sobolev mapping for proper kernels and the full Euclidean order-zero estimate. -/
theorem sobolev : Expected.sobolev :=
  ⟨LocalMapping.mapping, UniformMapping.mapping⟩

end JointExpansions.AN19.C02_05
