import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests

open P102.U4 TopologicalSpace

namespace JointAnalysis.AN07.D02_08Spec

/-- AN07-D02-08. The LF uniformity on smooth compactly supported functions. -/
def completeness : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)),
    CompleteSpace (TestSpace 𝕜 Ω)

end JointAnalysis.AN07.D02_08Spec
