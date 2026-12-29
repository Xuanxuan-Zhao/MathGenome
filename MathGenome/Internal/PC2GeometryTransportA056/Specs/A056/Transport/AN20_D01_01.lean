import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTransportData

open MeasureTheory
open scoped ENNReal
namespace A056.OTTransportData.Spec

/-- AN20-D01-01. The map and inverse are Borel representatives. -/
def boundedPotentials : Prop :=
  ∀ {n : ℕ} {μ ν : ProbabilityMeasure (E n)} {f g : E n → ℝ≥0∞}
    {Λ : Set (E n)}, Input μ ν f g Λ →
    ∃ (u : E n → ℝ) (T S : E n → E n), Solution μ ν Λ u T S

end A056.OTTransportData.Spec
