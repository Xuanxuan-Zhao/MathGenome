import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05

namespace JointAnalysis.AN08.C06_10Spec

def descent : Prop :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X], Specs.HasApproximationProperty 𝕜 (X →L[𝕜] 𝕜) →
      Specs.HasApproximationProperty 𝕜 X

end JointAnalysis.AN08.C06_10Spec
