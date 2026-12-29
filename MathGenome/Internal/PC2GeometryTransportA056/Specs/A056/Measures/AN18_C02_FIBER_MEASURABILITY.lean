import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FiberData

open MeasureTheory
namespace A056.FiberMeasurabilitySpec

/-- Both domain and target Lebesgue measurability use the completion of volume. -/
def statement : Prop :=
  ∀ {n k : ℕ}, 1 ≤ k → k ≤ n → ∀ {U S : Set (E n)} {f : E n → E k},
    LocallyLipschitzOn U f → S ⊆ U → NullMeasurableSet S (euclideanVolume n) →
    (∀ᵐ y ∂euclideanVolume k, NullMeasurableSet (fiber S f y) (H (↑(n-k) : ℝ))) ∧
    AEMeasurable (fun y => H (↑(n-k) : ℝ) (fiber S f y)) (euclideanVolume k)

end A056.FiberMeasurabilitySpec
