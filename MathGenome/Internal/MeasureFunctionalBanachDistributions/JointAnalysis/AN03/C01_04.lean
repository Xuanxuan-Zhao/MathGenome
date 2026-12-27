import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C01_04
import MathGenome.Internal.RealAnalysis.D11.Ch02.Extension

open D11.Ch02.PremeasureAgreement D11.Ch02.Extension

universe u

namespace JointAnalysis.AN03.C01_04

/-- AN03-C01-04. The covering construction restricts to the generated
sigma-algebra even when the premeasure has no finite-cost exhaustion. -/
theorem premeasure_extension :
    Specs.JointAnalysis.AN03.C01_04.premeasure_extension.{u} := by
  intro X A hA p
  exact ⟨coveringOuterMeasure p, coveringOuterMeasure_apply p,
    fun s => algebra_measurable p s.2, coveringOuterMeasure_agrees p,
    extension p, extension_apply p, extension_agrees p, extension_unique p⟩

end JointAnalysis.AN03.C01_04
