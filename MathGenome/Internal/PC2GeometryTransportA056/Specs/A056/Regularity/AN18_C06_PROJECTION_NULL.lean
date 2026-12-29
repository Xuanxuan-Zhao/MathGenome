import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMaps
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMeasure
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory
namespace A056.ProjectionNullSpec

def mass_null : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → ∀ (T : AmbientCurrent N m), CompactNormal T →
    ∃ h : HasLocallyFiniteMass T,
      (∀ A : Set (E N), H m A = 0 → currentMeasure T h (Subtype.val ⁻¹' A) = 0) ∧
      (∀ A : Set (E N), MeasurableSet A → PurelyUnrectifiable m A →
        SigmaFinite ((H (X := E N) m).restrict A) →
        currentMeasure T h (Subtype.val ⁻¹' A) = 0)

end A056.ProjectionNullSpec
