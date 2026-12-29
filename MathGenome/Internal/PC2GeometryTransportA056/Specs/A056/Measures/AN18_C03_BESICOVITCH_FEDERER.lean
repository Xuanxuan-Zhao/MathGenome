import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RotationData

open MeasureTheory
open scoped ENNReal

namespace A056.BesicovitchFedererSpec

def pure_iff : Prop :=
  ∀ {m n : ℕ}, 0 < m → m < n → ∀ {A : Set (E n)},
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A →
    H m A < ∞ → ∀ V : G n m,
    PurelyUnrectifiable m A ↔ ∀ᵐ Q ∂planeLaw V, H m (Q.val '' A) = 0

def positive : Prop :=
  ∀ {m n : ℕ}, 0 < m → m < n → ∀ {A : Set (E n)},
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A →
    CountablyRectifiable m A → 0 < H m A →
    ∀ V : G n m, ∀ᵐ Q ∂planeLaw V, 0 < H m (Q.val '' A)

def rectifiable_iff : Prop :=
  ∀ {m n : ℕ}, 0 < m → m < n → ∀ {A : Set (E n)},
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A →
    H m A < ∞ → ∀ V : G n m,
    CountablyRectifiable m A ↔
      ∀ B ⊆ A, MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] B →
        0 < H m B → ∀ᵐ Q ∂planeLaw V, 0 < H m (Q.val '' B)

end A056.BesicovitchFedererSpec
