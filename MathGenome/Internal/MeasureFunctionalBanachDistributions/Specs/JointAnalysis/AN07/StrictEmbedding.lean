import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrictSystem

open Topology
namespace JointAnalysis.AN07.StrictEmbeddingSpec

universe u v w

def Extension : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
    [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
    (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E], IsStrictSystem j →
    ∀ n (p : Seminorm 𝕜 (F n)), Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ x, q (j n x) = p x

def ClosedSteps : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
    [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
    (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E], IsStrictSystem j →
    T2Space E ∧ ∀ n, IsClosedEmbedding (j n)

end JointAnalysis.AN07.StrictEmbeddingSpec
