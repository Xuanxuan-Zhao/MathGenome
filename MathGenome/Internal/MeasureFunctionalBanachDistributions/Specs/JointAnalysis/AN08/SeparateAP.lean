import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NullSequences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05

namespace JointAnalysis.AN08.Specs

/-- Separation in c₀(X) in the converse of AN08-C06-09. -/
def SeparateAP : Prop :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X], ¬ HasApproximationProperty 𝕜 X →
    ∃ (w : NullSequences 𝕜 X) (L : NullSequences 𝕜 X →L[𝕜] 𝕜),
      L w = 1 ∧ ∀ F ∈ finiteRank 𝕜 X X, ∃ v : NullSequences 𝕜 X,
        (∀ n, v.val n = F (w.val n)) ∧ L v = 0

end JointAnalysis.AN08.Specs
