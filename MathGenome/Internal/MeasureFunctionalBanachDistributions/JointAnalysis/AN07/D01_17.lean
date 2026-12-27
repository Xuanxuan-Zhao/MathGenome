import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_17
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearSubspace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearQuotient

namespace JointAnalysis.AN07.D01_17

theorem permanence : Spec.Permanence := by
  intro 𝕜 E _ _ _ _ _ _ _ _ _ _ hn M
  exact ⟨NuclearSubspace.subspace hn M, NuclearQuotient.quotientNuclear hn M⟩

end JointAnalysis.AN07.D01_17
