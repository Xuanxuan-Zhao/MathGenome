import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrictSystem

open ExpandedFA.P1 Topology

namespace JointAnalysis.AN07.D02_05Spec

universe u v w

/-- AN07-D02-05. Step zero represents the first space in the sequence. -/
def closedStepsAndBoundedSets : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
    [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
    (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E], IsStrictSystem j →
    T2Space E ∧ (∀ n, IsClosedEmbedding (j n)) ∧
      ∀ B : Set E, Bounded B ↔
        ∃ n, B ⊆ LinearMap.range (j n) ∧ Bounded (j n ⁻¹' B)

end JointAnalysis.AN07.D02_05Spec
