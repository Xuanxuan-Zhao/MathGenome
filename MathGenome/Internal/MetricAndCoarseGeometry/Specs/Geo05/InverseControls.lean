import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse

open scoped NNReal

namespace Specs.Geo05

universe u v

/-- An approximate right inverse of a coarse embedding is a coarse embedding
and is also a left inverse up to bounded distance. -/
def coarseEmbedding_inverseControls : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {f : X → Y} {g : Y → X} {A : ℝ≥0},
    IsCoarseEmbedding f →
    (∀ y, dist (f (g y)) y ≤ (A : ℝ)) →
    IsCoarseEmbedding g ∧ AtBoundedDistance (g ∘ f) id

end Specs.Geo05
