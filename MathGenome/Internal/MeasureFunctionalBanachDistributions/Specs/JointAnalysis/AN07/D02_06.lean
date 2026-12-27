import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrictSystem

open ExpandedFA.P1 Filter Topology

namespace JointAnalysis.AN07.D02_06Spec

universe u v w

def sequentiallyComplete (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  ∀ x : ℕ → X, CauchyNet x → ∃ a, Tendsto x atTop (𝓝 a)

/-- AN07-D02-06, with the translation uniformities of the given topologies. -/
def completeness : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    {F : ℕ → Type w} [∀ n, AddCommGroup (F n)] [∀ n, Module 𝕜 (F n)]
    [∀ n, TopologicalSpace (F n)] [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ 𝕜 (F n)]
    (j : ∀ n, F n →ₗ[𝕜] E) [TopologicalSpace E] (h : IsStrictSystem j),
    ((∀ n, @TranslationComplete (F n) _ _ (h.1.lcs n).1.1) →
      @TranslationComplete E _ _ h.2.isTopologicalAddGroup) ∧
    ((∀ n, sequentiallyComplete (F n)) → sequentiallyComplete E)

end JointAnalysis.AN07.D02_06Spec
