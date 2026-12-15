import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Bounded

open Filter MeasureTheory Set
open scoped Topology

namespace Geo05.Specs

/-- Small finite Borel partitions whose cells are continuity sets for the given law. -/
def SmallCellsSpec : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) {ε : ℝ}, 0 < ε →
    ∃ (n : ℕ) (A : Fin n → Set X),
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = univ ∧
      ∀ i, (A i).Nonempty ∧ MeasurableSet (A i) ∧ Metric.diam (A i) ≤ ε ∧
        (μ : Measure X) (frontier (A i)) = 0

/-- Real masses of the cells of any such partition converge under narrow convergence.
The weak topology of `ProbabilityMeasure X` is the topology of integration against
continuous test functions on compact `X`. -/
def SmallCellMassesSpec : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X},
    Tendsto μs atTop (𝓝 μ) →
    ∀ {A : Set X}, (μ : Measure X) (frontier A) = 0 →
      Tendsto (fun j => (μs j : Measure X).real A) atTop (𝓝 ((μ : Measure X).real A))

end Geo05.Specs
