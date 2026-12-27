import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C01_03
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.James

namespace JointAnalysis.AN08.C01_03

universe u v

theorem weakCompact_iff_attainment : Spec.weakCompact_iff_attainment.{u,v} := by
  intro 𝕜 X _ _ _ _ A hne hclosed
  exact (ExpandedFA.P1.James.attainment_equivalences 𝕜 X A hne hclosed).2.2

theorem reflexive_iff_norm_attainment : Spec.reflexive_iff_norm_attainment.{u,v} :=
  ExpandedFA.P1.James.reflexive_iff_norm_attainment

end JointAnalysis.AN08.C01_03
