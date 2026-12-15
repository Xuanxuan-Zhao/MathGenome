import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MLaws

open MeasureTheory

namespace Specs.Geo05

universe u

/-- The common compact realization and Borel approximation criteria for measured
Gromov–Hausdorff convergence agree for compact metric probability spaces. -/
def measuredGH_iff : Prop :=
  ∀ {Xₙ : ℕ → Type u} {X : Type u}
    [∀ n, MetricSpace (Xₙ n)] [∀ n, CompactSpace (Xₙ n)]
    [∀ n, MeasurableSpace (Xₙ n)] [∀ n, BorelSpace (Xₙ n)]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (mₙ : (n : ℕ) → ProbabilityMeasure (Xₙ n)) (m : ProbabilityMeasure X),
    HasCommonMeasuredRealization mₙ m ↔ HasMeasuredApproximationMaps mₙ m

end Specs.Geo05
