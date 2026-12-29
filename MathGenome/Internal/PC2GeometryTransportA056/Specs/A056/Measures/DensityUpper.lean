import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData

open MeasureTheory
namespace A056.DensityUpperSpec

def upper : Prop :=
  ∀ {n m : ℕ} {S : Set (E n)}, 1 ≤ m → m ≤ n →
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    ∀ᵐ x ∂(H m).restrict S, setUpperDensity m S x ≤ 1

end A056.DensityUpperSpec
