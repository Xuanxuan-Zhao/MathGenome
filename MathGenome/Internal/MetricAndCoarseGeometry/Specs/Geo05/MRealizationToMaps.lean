import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MLaws

open MeasureTheory

namespace Specs.Geo05

universe u

/-- The common-realization criterion implies the Borel-map criterion in D03.01. -/
def measuredApproximationMaps_of_commonMeasuredRealization : Prop :=
  ∀ {Xₙ : ℕ → Type u} {X : Type u}
    [∀ n, MetricSpace (Xₙ n)] [∀ n, CompactSpace (Xₙ n)]
    [∀ n, MeasurableSpace (Xₙ n)] [∀ n, BorelSpace (Xₙ n)]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {mₙ : (n : ℕ) → ProbabilityMeasure (Xₙ n)} {m : ProbabilityMeasure X},
    HasCommonMeasuredRealization mₙ m → HasMeasuredApproximationMaps mₙ m

end Specs.Geo05
