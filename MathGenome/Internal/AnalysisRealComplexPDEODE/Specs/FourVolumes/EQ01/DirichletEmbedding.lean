import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

namespace FourVolumes.EQ01.DirichletEmbedding.Spec
open Spatial.Spec TopologicalSpace

/-- The full-norm Dirichlet inclusion on any open set. Its continuous
linear map is the canonical zero-order projection on the Sobolev graph. -/
def embedding : Prop :=
  ∀ {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n),
    CompleteSpace (H10 𝕜 Ω) ∧ CompleteSpace (Lp 𝕜 Ω 2) ∧
    SeparableSpace (H10 𝕜 Ω) ∧ SeparableSpace (Lp 𝕜 Ω 2) ∧
    Function.Injective (P201.hZeroUnderlying (𝕜 := 𝕜) Ω) ∧
    DenseRange (P201.hZeroUnderlying (𝕜 := 𝕜) Ω) ∧
    Continuous (P201.hZeroUnderlying (𝕜 := 𝕜) Ω)

end FourVolumes.EQ01.DirichletEmbedding.Spec
