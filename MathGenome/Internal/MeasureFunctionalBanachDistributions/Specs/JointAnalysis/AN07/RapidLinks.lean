import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.RapidSequences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearCofinal

namespace JointAnalysis.AN07.RapidLinks.Spec
open RapidSequences

/-- AN07-D01-15, nuclearity of the rapid sequence space. -/
def Nuclear : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜], ∃ _inst : LocallyConvexSpace ℝ (S 𝕜),
    D01_10.Spec.NuclearSpaceValue 𝕜 (S 𝕜)

end JointAnalysis.AN07.RapidLinks.Spec
