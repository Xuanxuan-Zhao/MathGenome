import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import Mathlib.MeasureTheory.Measure.Tight

open MeasureTheory
namespace A056.OT.Spec

/-- Metric Cauchy criterion written explicitly using the Wasserstein distance. -/
def wpCauchyTight : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    (μ : ℕ → Pp X p hp),
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Wp (μ m) (μ n) < ε) →
    IsTightMeasureSet (Set.range fun n => (μ n).law.toMeasure)

end A056.OT.Spec
