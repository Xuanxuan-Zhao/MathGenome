import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DistinctDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakToStrong

open TopologicalSpace Topology Filter P102.U4

namespace JointAnalysis.AN07.D04_03.Spec

/-- Compare the two topologies on the same underlying weak dual. -/
def Distinct : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)),
    1 ≤ d → (Ω : Set (Space d)).Nonempty →
    (inferInstance : TopologicalSpace (WeakDual 𝕜 (TestSpace 𝕜 Ω))) ≠
      TopologicalSpace.induced (fun u => WeakDual.toStrongDual u)
        (inferInstance : TopologicalSpace (DistributionSpace 𝕜 Ω))

def SameLimits : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (u : ℕ → DistributionSpace 𝕜 Ω) (v : DistributionSpace 𝕜 Ω),
    Tendsto (fun j => StrongDual.toWeakDual (u j)) atTop (𝓝 (StrongDual.toWeakDual v)) ↔
      Tendsto u atTop (𝓝 v)

end JointAnalysis.AN07.D04_03.Spec
