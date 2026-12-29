import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData

open MeasureTheory Metric
open scoped ENNReal

namespace A056

def phasePerimeterSpec : Prop :=
  ∀ (n : ℕ) [NeZero n] (a : ℝ), 0 < a → ∃ c : ℝ, 0 < c ∧
    ∀ {Ω s : Set (E n)}, IsOpen Ω → HasLocallyFinitePerimeter Ω s →
    ∀ {μ : Measure Ω}, IsPerimeterMeasure s μ →
    ∀ (x : E n) (r : ℝ), 0 < r → ball x r ⊆ Ω →
      ENNReal.ofReal a * euclideanVolume n (ball x r) ≤ euclideanVolume n (s ∩ ball x r) →
      ENNReal.ofReal a * euclideanVolume n (ball x r) ≤ euclideanVolume n (ball x r \ s) →
      ENNReal.ofReal c * ENNReal.ofReal r ^ (n - 1) ≤ μ (Subtype.val ⁻¹' ball x r)

end A056
