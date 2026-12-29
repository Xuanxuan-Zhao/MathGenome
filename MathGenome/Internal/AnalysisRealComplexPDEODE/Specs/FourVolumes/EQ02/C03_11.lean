import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ChartFlow
open Set
open scoped Manifold ContDiff
namespace FourVolumes.EQ02.FlowBoxSpec
universe u w

def straightening : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (_hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M))) (a : M),
    v a ≠ 0 ↔ ∃ (K : Submodule ℝ E) (c : OpenPartialHomeomorph M (ℝ × K)),
      a ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ × K) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ × K) 𝓘(ℝ,E) ∞ c.symm c.target ∧
      ∀ x ∈ c.source, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ × K) c x (v x) = (1, 0)

def leavingChart : Prop :=
  ChartPathTypes.maximal.{u,w} ∧ ChartFlowSpec.flow.{u,w} ∧ straightening.{u,w}

end FourVolumes.EQ02.FlowBoxSpec
