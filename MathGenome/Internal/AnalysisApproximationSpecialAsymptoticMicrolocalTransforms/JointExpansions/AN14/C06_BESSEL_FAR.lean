import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C06_BESSEL_FAR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.FarK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.FarI
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.FarHankel

namespace JointExpansions.AN14

theorem cylinder_far : Specs.cylinder_far :=
  ⟨fun ν => by simp [farA], besselK_far, besselI_far, hankelH1_far⟩

end JointExpansions.AN14
