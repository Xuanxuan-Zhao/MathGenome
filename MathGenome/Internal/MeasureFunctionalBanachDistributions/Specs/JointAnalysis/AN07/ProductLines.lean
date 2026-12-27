import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_10
import Mathlib.Analysis.Normed.Module.Convex

namespace JointAnalysis.AN07.ProductLines.Spec

/-- AN07-D01-15, scalar products with the product topology. -/
def NuclearProduct : Prop :=
  ∀ (𝕜 I : Type*) [RCLike 𝕜], D01_10.Spec.NuclearSpaceValue 𝕜 (I → 𝕜)

end JointAnalysis.AN07.ProductLines.Spec
