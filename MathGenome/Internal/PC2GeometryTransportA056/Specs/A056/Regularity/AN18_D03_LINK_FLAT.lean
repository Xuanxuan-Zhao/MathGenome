import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TangentConeData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace A056

def linkFlatSpec : Prop :=
  ∀ {m : ℕ} {s : Set (E (m+1))}
    {C : Varifold (univ : Set (E (m+1))) m},
    2 ≤ m → m ≤ 6 → GloballyMinimizesPerimeter s → C.IsUnitBoundary s →
    C.val ≠ 0 → C.IsCone →
    (∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint m C.weight y) →
    ∃ e : E (m+1), ‖e‖ = 1 ∧
      Subtype.val '' C.M = {x | ⟪x, e⟫ = 0} ∧
      ∀ᵐ x ∂euclideanVolume (m+1), x ∈ s ↔ ⟪x, e⟫ < 0

end A056
