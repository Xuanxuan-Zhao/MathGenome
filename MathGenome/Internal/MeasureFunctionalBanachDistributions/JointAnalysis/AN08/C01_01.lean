import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C06_03

namespace JointAnalysis.AN08.C01_01

universe u v

theorem goldstine_and_reflexive_ball : Spec.goldstine_and_reflexive_ball.{u,v} :=
  ⟨AN07.C06_03.goldstine,
   AN07.C06_03.reflexive_iff_weakCompact_unitBall,
   ExpandedFA.P1.C14BallCharacterization.weakCompact_unitBall_iff_closed_bounded⟩

end JointAnalysis.AN08.C01_01
