import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory Filter
open scoped ENNReal Topology

namespace A056.ApproximateTangentSpec

def criterion : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {S : Set (E n)},
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    (CountablyRectifiable m S ↔ ∀ᵐ x ∂(H m).restrict S, ∃ P : G n m, HasApproxTangent S x P)

def ofFlat : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {S : Set (E n)},
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    ∀ (x : E n) (P : G n m) (c : ℝ≥0∞), 0 < c → c < ∞ →
    tendstoOnCompactTests (blowUp m ((H m).restrict S) x) (𝓝[>] 0)
      (c • (H m).restrict (planeSubspace P : Set (E n))) →
    HasApproxTangent S x P

end A056.ApproximateTangentSpec
