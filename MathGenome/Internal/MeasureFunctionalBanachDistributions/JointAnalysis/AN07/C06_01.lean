import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.Alaoglu

namespace JointAnalysis.AN07.C06_01

universe u v

theorem compactPolar : Spec.compactPolar.{u,v} :=
  ExpandedFA.P1.Alaoglu.neighborhood_polar_isCompact

theorem commonPolar : Spec.commonPolar.{u,v} :=
  ExpandedFA.P1.Alaoglu.equicontinuous_subset_polar

theorem compactDualBall : Spec.compactDualBall.{u,v} :=
  ExpandedFA.P1.Alaoglu.dual_unit_ball_isCompact

end JointAnalysis.AN07.C06_01
