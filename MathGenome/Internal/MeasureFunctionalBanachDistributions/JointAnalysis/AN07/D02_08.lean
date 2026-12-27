import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestStages
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_06

namespace JointAnalysis.AN07.D02_08

/-- The canonical test-function uniformity is the right additive uniformity
of the strict limit, so completeness follows from that of the Fréchet stages. -/
theorem completeness : D02_08Spec.completeness := by
  intro d 𝕜 _ Ω
  obtain ⟨e⟩ := TestStages.exhaustions.1 d Ω
  have hs := (TestStages.strict d 𝕜 Ω e).1
  apply (D02_06.completeness _ hs).1
  intro n
  obtain ⟨_, _, _, hc⟩ := (TestStages.stages d 𝕜 (e.compact n)).1.1
  exact hc

end JointAnalysis.AN07.D02_08
