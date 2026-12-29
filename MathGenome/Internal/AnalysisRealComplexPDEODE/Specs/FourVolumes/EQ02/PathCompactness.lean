import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Inclusions

open Set MeasureTheory FourVolumes.EQ02
open scoped NNReal
noncomputable section
namespace Specs.FourVolumes.EQ02.PathCompactness
universe u

def pathCompactnessType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E} {T : ℝ}, 0 ≤ T → IsClosed K →
    CompactValuesOn K F → ConvexValuesOn K F → InclusionUSCOn K F →
    (∀ A : Set E, IsCompact A → A ⊆ K → ∃ L : ℝ≥0, ∀ x : ℝ → E,
      InclusionPath K F (Icc 0 T) x → x 0 ∈ A →
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖deriv x t‖ ≤ (L : ℝ)) →
    (∀ A : Set E, IsCompact A → IsCompact (⋃ ξ ∈ A, InclusionPathsFrom K F T ξ)) ∧
    InclusionPathsUSCOn K F T

end Specs.FourVolumes.EQ02.PathCompactness
