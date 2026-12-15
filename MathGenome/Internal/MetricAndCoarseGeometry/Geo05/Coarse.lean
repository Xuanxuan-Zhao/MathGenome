import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse

open scoped NNReal

namespace Geo05

universe u v

abbrev AtBoundedDistance : Specs.Geo05.AtBoundedDistanceType.{u, v} :=
  @Specs.Geo05.AtBoundedDistance

abbrev IsCoarseEmbedding : Specs.Geo05.IsCoarseEmbeddingType.{u, v} :=
  @Specs.Geo05.IsCoarseEmbedding

abbrev IsCoarselySurjective : Specs.Geo05.IsCoarselySurjectiveType.{u, v} :=
  @Specs.Geo05.IsCoarselySurjective

abbrev IsCoarseEquivalence : Specs.Geo05.IsCoarseEquivalenceType.{u, v} :=
  @Specs.Geo05.IsCoarseEquivalence

abbrev IsQuasiIsometricEmbeddingWith : Specs.Geo05.IsQuasiIsometricEmbeddingWithType.{u, v} :=
  @Specs.Geo05.IsQuasiIsometricEmbeddingWith

abbrev IsQuasiIsometricEmbedding : Specs.Geo05.IsQuasiIsometricEmbeddingType.{u, v} :=
  @Specs.Geo05.IsQuasiIsometricEmbedding

abbrev IsQuasiIsometry : Specs.Geo05.IsQuasiIsometryType.{u, v} :=
  @Specs.Geo05.IsQuasiIsometry

abbrev IsInverseUpToBoundedDistance : Specs.Geo05.IsInverseUpToBoundedDistanceType.{u, v} :=
  @Specs.Geo05.IsInverseUpToBoundedDistance

theorem isCoarselySurjective_iff {X : Type u} {Y : Type v} [MetricSpace Y] {f : X → Y} :
    IsCoarselySurjective f ↔ ∃ D : ℝ≥0, ∀ y, ∃ x, dist (f x) y ≤ (D : ℝ) := by
  change (∃ D : ℝ≥0, IsDenseWithin D Set.univ (Set.range f)) ↔ _
  simp only [isDenseWithin_range_iff, Set.mem_univ, true_implies]

end Geo05
