import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.CompactDual

namespace JointAnalysis.AN07.Expected
open TopologicalSpace P102.U4

/-- AN07-D04-02. The inverse in compactDual gives the formula for every
support cutoff. Uniqueness here only requires agreement on tests. -/
def localOrderAndCompactSupport : Prop :=
  LocalOrder ∧ compactDual ∧
    ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
      (u : DistributionSpace 𝕜 Ω), IsCompact (relativeSupport u) →
      ∃! L : SmoothFunctions 𝕜 Ω →L[𝕜] 𝕜,
        ∀ φ : TestSpace 𝕜 Ω, L (testToSmooth 𝕜 φ) = u φ

end JointAnalysis.AN07.Expected
