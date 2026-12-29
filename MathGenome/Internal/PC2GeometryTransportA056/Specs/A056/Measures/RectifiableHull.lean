import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory

namespace A056.RectifiableHullSpec

/-- A Borel hull preserving outer mass simultaneously in every Borel window. -/
def rectifiableHull : Prop :=
  ∀ {m n : ℕ} {S : Set (E n)}, CountablyRectifiable m S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    ∃ B : Set (E n), S ⊆ B ∧ MeasurableSet B ∧ CountablyRectifiable m B ∧
      IsLocallyFiniteMeasure ((H m).restrict B) ∧
      ∀ W : Set (E n), MeasurableSet W → H m (B ∩ W) = H m (S ∩ W)

end A056.RectifiableHullSpec
