import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTransportData

open MeasureTheory
open scoped ENNReal
namespace A056.OTTransportData.Checked

abbrev Input {n : ℕ} (μ ν : ProbabilityMeasure (E n)) (f g : E n → ℝ≥0∞)
    (Λ : Set (E n)) : Prop :=
  A056.OTTransportData.Input μ ν f g Λ

abbrev Solution {n : ℕ} (μ ν : ProbabilityMeasure (E n)) (Λ : Set (E n))
    (u : E n → ℝ) (T S : E n → E n) : Prop :=
  A056.OTTransportData.Solution μ ν Λ u T S

end A056.OTTransportData.Checked
