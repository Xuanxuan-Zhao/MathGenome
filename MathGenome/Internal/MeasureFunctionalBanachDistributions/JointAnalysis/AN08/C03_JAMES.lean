import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_JAMES
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_PROJECTIONS
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.DualBases

namespace JointAnalysis.AN08.Bases
open ExpandedFA.P1
universe u v

/-- James's criteria with a given continuous coordinate system. -/
theorem jamesForBasis : DualBases.Spec.DualBases.{u,v} :=
  DualBases.dual_bases

/-- AN08-C03-JAMES for a sequence with unique norm-convergent expansions. -/
theorem james : DualBases.Spec.RawDualBases.{u,v} := by
  intro 𝕜 E _ _ _ _ e h
  obtain ⟨b, he, hc, _⟩ := continuousBasis h
  exact ⟨b, he, hc, jamesForBasis b⟩

end JointAnalysis.AN08.Bases
