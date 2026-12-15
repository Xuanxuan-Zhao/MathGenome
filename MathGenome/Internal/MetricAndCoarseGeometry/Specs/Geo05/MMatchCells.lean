import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings
import Mathlib.Topology.MetricSpace.Bounded

open MeasureTheory Set Function
open scoped BigOperators

universe u v

namespace Geo05.Specs.MMatchCells

/-- Matching the common mass on each cell bounds the cost of a coupling. -/
def matchCellsType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ι : Type v} [Fintype ι] (μ ν : ProbabilityMeasure X) (A : ι → Set X) (ε : ℝ),
    0 ≤ ε →
    (∀ i, MeasurableSet (A i)) →
    Pairwise (Disjoint on A) →
    (⋃ i, A i) = univ →
    (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ ε) →
    ∃ π ∈ MCouplings.couplingsValue μ ν,
      MCouplings.transportCostValue π ≤
        ε ^ 2 + (Metric.diam (univ : Set X)) ^ 2 *
          ((∑ i, |μ.toMeasure.real (A i) - ν.toMeasure.real (A i)|) / 2)

end Geo05.Specs.MMatchCells
