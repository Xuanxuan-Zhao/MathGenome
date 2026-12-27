import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_03
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14BallCharacterization

namespace JointAnalysis.AN07.C06_03

open ExpandedFA.P1
universe u v

theorem goldstine : Spec.goldstine.{u,v} :=
  C14Goldstine.goldstine_density

theorem reflexive_iff_weakCompact_unitBall : Spec.reflexive_iff_weakCompact_unitBall.{u,v} :=
  C14BallCharacterization.reflexive_iff_weakCompact_unitBall

theorem weakCompact_of_bounded_closed : Spec.weakCompact_of_bounded_closed.{u,v} := by
  intro 𝕜 E _ _ _ _ hR
  have hBall := (reflexive_iff_weakCompact_unitBall 𝕜 E).mp hR
  exact (C14BallCharacterization.weakCompact_unitBall_iff_closed_bounded 𝕜 E).mp hBall

end JointAnalysis.AN07.C06_03
