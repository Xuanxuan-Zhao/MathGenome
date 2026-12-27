import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_03

namespace JointAnalysis.AN08.C01_01.Spec

open ExpandedFA.P1
universe u v

/-- AN08-C01-01. Weak-star closure of the canonical ball image, and the
two successive equivalences (1) ↔ (2) and (2) ↔ (3). Density holds
even without completeness. Both equivalences concern Banach spaces. -/
def goldstine_and_reflexive_ball : Prop :=
  C14Goldstine.Spec.Density.{u,v} ∧
  C14BallCharacterization.Spec.ReflexiveIffCompactBall.{u,v} ∧
  C14BallCharacterization.Spec.CompactBallIffClosedBounded.{u,v}

end JointAnalysis.AN08.C01_01.Spec
