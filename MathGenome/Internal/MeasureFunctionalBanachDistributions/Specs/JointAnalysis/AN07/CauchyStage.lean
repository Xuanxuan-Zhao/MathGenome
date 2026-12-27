import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrictSystem

open ExpandedFA.P1 Topology

namespace JointAnalysis.AN07.CauchyStageSpec

universe u v w z

/-- The fixed stage in the net argument of AN07-D02-06. -/
def MeetsStage : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
    [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
    (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E], IsStrictSystem j →
    ∀ {ι : Type z} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (x : ι → E),
      CauchyNet x → ∃ n, ∀ U ∈ 𝓝 (0 : E), ∀ a, ∃ b ≥ a, ∃ y : F n, j n y - x b ∈ U

end JointAnalysis.AN07.CauchyStageSpec
