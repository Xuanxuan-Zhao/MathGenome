import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_09
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C01RieszLemma
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C01CompactBall

namespace JointAnalysis.AN07.C01_09

theorem riesz_lemma : Spec.RieszLemma :=
  ExpandedFA.P1.C01RieszLemma.riesz_lemma

theorem compact_closed_unit_ball_iff_finite_dimensional : Spec.CompactUnitBall :=
  ExpandedFA.P1.C01CompactBall.compact_closed_unit_ball_iff_finite_dimensional

end JointAnalysis.AN07.C01_09
