import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory
open scoped ENNReal

namespace A056.TangentCompatibilitySpec

def tangentCompatibility : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {S U : Set (E n)},
    CountablyRectifiable m S → IsLocallyFiniteMeasure ((H m).restrict S) →
    CountablyRectifiable m U → IsLocallyFiniteMeasure ((H m).restrict U) →
    ∀ᵐ x ∂H m, x ∈ S ∩ U →
      ∃ P : G n m, HasApproxTangent S x P ∧ HasApproxTangent U x P ∧
        ∀ Q : G n m, HasApproxTangent S x Q ∨ HasApproxTangent U x Q → Q = P

/-- Simultaneous compatibility for all pairs of finite restrictions. -/
def finitePieceTangents : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ (D F : ℕ → Set (E n)),
    (∀ i, CountablyRectifiable m (D i) ∧ H m (D i) < ⊤) →
    (∀ j, CountablyRectifiable m (F j) ∧ H m (F j) < ⊤) →
    ∀ᵐ x ∂H m, ∀ i j, x ∈ D i ∩ F j →
      ∃ P : G n m, HasApproxTangent (D i) x P ∧ HasApproxTangent (F j) x P ∧
        ∀ Q : G n m, HasApproxTangent (D i) x Q ∨ HasApproxTangent (F j) x Q → Q = P

def chartTangentCompatibility : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {S U : Set (E n)} {T V : E n → G n m},
    CountablyRectifiable m S → CountablyRectifiable m U →
    HasChartTangents S T → HasChartTangents U V →
    ∀ᵐ x ∂H m, x ∈ S ∩ U → T x = V x

end A056.TangentCompatibilitySpec
