import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.DensityApprox
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_12

namespace Specs.JointAnalysis.AN08

/-- AN08-D02-06, implication (3) → (1), with arbitrary test-space universe. -/
def DentableDensity.{v,u} : Prop :=
  ∀ {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (∀ C : Set X, C.Nonempty → Bornology.IsBounded C → IsClosed C →
      Convex ℝ C → Dentable C) → AN03.C03_12.RNPValue.{v,u} X

end Specs.JointAnalysis.AN08
