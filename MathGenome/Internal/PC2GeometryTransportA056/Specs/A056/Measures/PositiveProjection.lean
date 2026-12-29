import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RotationData

open MeasureTheory
namespace A056.PositiveProjectionSpec

/-- The positive projection assertion of Theorem 3.10, for any base plane
of the invariant probability and with no upper bound on the mass. -/
def positiveProjection : Prop :=
  ∀ {m n : ℕ}, 0 < m → m < n → ∀ {S : Set (E n)},
    NullMeasurableSet S (H m) → CountablyRectifiable m S → 0 < H m S →
    ∀ V : G n m, ∀ᵐ Q ∂planeLaw V, 0 < H m (Q.val '' S)

end A056.PositiveProjectionSpec
