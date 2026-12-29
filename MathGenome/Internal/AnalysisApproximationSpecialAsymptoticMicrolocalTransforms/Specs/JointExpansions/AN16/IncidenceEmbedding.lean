import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.CosetGeometry

open GeoEleven
open scoped ContDiff Manifold

namespace Specs.JointExpansions.AN16

universe u v

def incidenceEmbedding : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [CompactSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (H K : Subgroup G),
    IsClosed (H : Set G) → IsClosed (K : Set G) →
    ∃ (X : CosetModel E H) (Y : CosetModel E K) (Z : CosetModel E (H ⊓ K)),
      CosetProjection Z X inf_le_left ∧ CosetProjection Z Y inf_le_right ∧
      letI := X.charts
      letI := Y.charts
      letI := Z.charts
      SmoothEmbedding 𝓘(ℝ, Z.model) (𝓘(ℝ, X.model).prod 𝓘(ℝ, Y.model))
        (fun z : G ⧸ (H ⊓ K) =>
          (Subgroup.quotientMapOfLE (show H ⊓ K ≤ H from inf_le_left) z,
           Subgroup.quotientMapOfLE (show H ⊓ K ≤ K from inf_le_right) z))

end Specs.JointExpansions.AN16
