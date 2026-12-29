import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTACData

open MeasureTheory Set
open scoped ENNReal

namespace A056.Transport.Expected

universe u

/-- Includes p = 1 and p = 2. MemLp includes a.e. strong measurability. -/
def metricSpeed_minimal : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] {f : ℝ → Z} {a b : ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℝ → ℝ}, IsACControl p f a b g →
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      HasMetricSpeed f (Icc a b) t (metricSpeed f (Icc a b) t)) ∧
    IsACControl p f a b (metricSpeed f (Icc a b)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b), metricSpeed f (Icc a b) t ≤ g t)

end A056.Transport.Expected
