import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrictSystem

namespace JointAnalysis.AN07.StrictEscapeSpec

universe u v w

/-- The escaping-set construction in AN07-D02-05. -/
def Unbounded : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
    [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
    (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E], IsStrictSystem j →
    ∀ B : Set E, (∀ n, ∃ x ∈ B, x ∉ LinearMap.range (j n)) →
      ∃ p : Seminorm 𝕜 E, Continuous p ∧ ∀ C : ℝ, ∃ x ∈ B, C < p x

end JointAnalysis.AN07.StrictEscapeSpec
