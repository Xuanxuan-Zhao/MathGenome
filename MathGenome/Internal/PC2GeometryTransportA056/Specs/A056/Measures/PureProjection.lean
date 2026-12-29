import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RotationData

open MeasureTheory
open scoped ENNReal

namespace A056.PureProjectionSpec

def statement : Prop :=
  ∀ {n m : ℕ}, 0 < m → m < n → ∀ {A : Set (E n)},
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A →
    H m A < ∞ → PurelyUnrectifiable m A →
    ∀ Q₀ : G n m, ∀ᵐ Q ∂planeLaw Q₀, H m (Q.val '' A) = 0

end A056.PureProjectionSpec
