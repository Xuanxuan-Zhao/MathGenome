import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BoundedSets

open TopologicalSpace Topology Filter P102.U4 ExpandedFA.P1

namespace JointAnalysis.AN07.WeakToStrongSpec

def UniformOnBounded : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (u : ℕ → DistributionSpace 𝕜 Ω) (v : DistributionSpace 𝕜 Ω),
    (∀ φ : TestSpace 𝕜 Ω, Tendsto (fun j => u j φ) atTop (𝓝 (v φ))) →
    ∀ A : Set (TestSpace 𝕜 Ω), Bounded A →
      TendstoUniformlyOn (fun j φ => u j φ) (fun φ => v φ) atTop A

end JointAnalysis.AN07.WeakToStrongSpec
