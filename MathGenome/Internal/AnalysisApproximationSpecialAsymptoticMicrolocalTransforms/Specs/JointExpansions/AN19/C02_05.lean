import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LocalMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.UniformMapping

namespace JointExpansions.AN19.C02_05.Expected

/-- AN19-C02-05. Local continuity with one input cutoff for all real orders,
and the global finite-seminorm estimate on physical L². -/
def sobolev : Prop :=
  LocalMapping.Expected.mapping ∧ UniformMapping.Expected.mapping

end JointExpansions.AN19.C02_05.Expected
