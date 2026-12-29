import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.GramVolumes

open MeasureTheory
open scoped ENNReal
namespace A056.LinearSlicesSpec

def formula : Prop :=
  ∀ {m n : ℕ}, m ≤ n → ∀ (A : E n →L[ℝ] E m) (s : Set (E n)),
    NullMeasurableSet s (euclideanVolume n) →
    let f := fun y : E m => H ((n - m : ℕ) : ℝ) (s ∩ A ⁻¹' {y})
    AEMeasurable f (euclideanVolume m) ∧
      (∫⁻ y, f y ∂euclideanVolume m) = ENNReal.ofReal (rowJacobian A) * lebesgueVolume n s

end A056.LinearSlicesSpec
