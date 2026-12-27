import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BilinearBound
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SeparateBilinear

namespace JointAnalysis.AN07.D04_06

theorem separateContinuity : D04_06Spec.SeparateContinuity := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF p q hp hq hmp hmq B hleft hright
  let := hE.1.choose
  let := hE.1.choose_spec.1
  let := hF.1.choose
  let := hF.1.choose_spec.1
  let := hF.1.choose_spec.2.1
  have hj := ExpandedFA.P1.separately_continuous_bilinear_continuous hE.1 B hleft hright
  exact ⟨BilinearBound.increasingBound hp hq hmp hmq B hj (normSeminorm 𝕜 𝕜)
    continuous_norm, hj⟩

end JointAnalysis.AN07.D04_06
