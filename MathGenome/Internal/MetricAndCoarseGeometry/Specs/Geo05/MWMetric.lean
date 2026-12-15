import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings

/-! The finite quadratic Wasserstein metric used in D03.02. -/

open MeasureTheory
open Geo05.Specs.MCouplings

universe u

namespace Geo05.Specs.MWMetric

def w2Nonneg : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ ν : ProbabilityMeasure X), 0 ≤ w2Value μ ν

def w2EqZero : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ ν : ProbabilityMeasure X), w2Value μ ν = 0 ↔ μ = ν

def w2Comm : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ ν : ProbabilityMeasure X), w2Value μ ν = w2Value ν μ

def w2Triangle : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ ν η : ProbabilityMeasure X), w2Value μ η ≤ w2Value μ ν + w2Value ν η

/-- The shared law copy admits a metric with the prescribed real-valued distance. -/
def wassersteinMetricExists : Prop :=
  ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ∃ m : MetricSpace (wassersteinSpaceValue X), ∀ a b : wassersteinSpaceValue X,
      @Dist.dist _ m.toPseudoMetricSpace.toDist a b =
        w2Value (wassersteinEquivValue X a) (wassersteinEquivValue X b)

end Geo05.Specs.MWMetric
