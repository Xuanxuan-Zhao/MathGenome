import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_05
import Mathlib.Topology.MetricSpace.HausdorffDistance

open MeasureTheory Metric
namespace A056.OT.Spec

/-- AN-20 3.4.6. The distance between sets is the infimum over B
of the distances to A. Both sets have positive probability. -/
def setDistanceBound : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : ℝ} (m : ProbabilityMeasure X), 0 < K → WeakCDInfinity K m →
    ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      0 < m.toMeasure.real A → 0 < m.toMeasure.real B →
      (⨅ y : B, infDist y.val A) ≤
        Real.sqrt (2 / K * Real.log (1 / m.toMeasure.real A)) +
        Real.sqrt (2 / K * Real.log (1 / m.toMeasure.real B))

/-- AN-20 3.4.6, complement of the open r-neighborhood. -/
def concentrationBound : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : ℝ} (m : ProbabilityMeasure X), 0 < K → WeakCDInfinity K m →
    ∀ A : Set X, MeasurableSet A → 0 < m.toMeasure.real A →
    ∀ r : ℝ, 0 ≤ r →
      m.toMeasure.real {x | infDist x A < r}ᶜ ≤
        Real.exp (-K / 2 * (max (r - Real.sqrt (2 / K * Real.log
          (1 / m.toMeasure.real A))) 0) ^ 2)

end A056.OT.Spec
