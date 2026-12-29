import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DirichletEmbedding
import MathGenome.LinearPDE.Topics.P201.Elliptic

namespace FourVolumes.EQ01.DirichletEmbedding
open Spatial.Spec TopologicalSpace
open scoped ENNReal

/-- The inclusion of the full-norm Dirichlet space into the L² pivot
is a continuous injection with dense range between separable Hilbert spaces. -/
theorem embedding : Spec.embedding := by
  intro n 𝕜 inst Ω
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp 𝕜 Ω 2) := by infer_instance
  have : SecondCountableTopology (H10 𝕜 Ω) := by
    change SecondCountableTopology ↥(P201Specs.hZeroSubmodule 𝕜 Ω)
    infer_instance
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    P201.Elliptic.Nonsymmetric.sobolev_injective 𝕜 Ω,
    P201.Elliptic.Nonsymmetric.sobolev_denseRange 𝕜 Ω,
    (P201.hZeroUnderlying (𝕜 := 𝕜) Ω).continuous⟩

end FourVolumes.EQ01.DirichletEmbedding
