import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_01

open TopologicalSpace Topology P102.U4 Bornology
namespace JointAnalysis.AN07.DistinctDual.Spec

/-- A ball of uniform convergence on bounded tests separates the two dual topologies. -/
def SeparatingBall : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)),
    1 ≤ d → (Ω : Set (Space d)).Nonempty →
    ∃ B : Set (TestSpace 𝕜 Ω), IsVonNBounded 𝕜 B ∧ B.Nonempty ∧
      {u : StrongDual 𝕜 (TestSpace 𝕜 Ω) |
        StrongDualSpec.qValue 𝕜 (TestSpace 𝕜 Ω) B u < 1} ∈ 𝓝 0 ∧
      {u : WeakDual 𝕜 (TestSpace 𝕜 Ω) |
        StrongDualSpec.qValue 𝕜 (TestSpace 𝕜 Ω) B u.toStrongDual < 1} ∉ 𝓝 0

end JointAnalysis.AN07.DistinctDual.Spec
