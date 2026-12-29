import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace A056

/-- Classification in boundary dimensions zero through six. We compare the
unit boundary varifold with the plane on the ambient Grassmann bundle. -/
def smallMinimizingConesSpec : Prop :=
  ∀ {m : ℕ}, m ≤ 6 → ∀ {s : Set (E (m+1))},
    GloballyMinimizesPerimeter s → IsSetCone s → perimeter s univ ≠ 0 →
    ∃ (e : E (m+1)) (P : G (m+1) m), ‖e‖ = 1 ∧
      s =ᵐ[euclideanVolume (m+1)] {x | ⟪x, e⟫ < 0} ∧
      (planeSubspace P : Set (E (m+1))) = {x | ⟪x, e⟫ = 0} ∧
      ∀ V : Varifold (univ : Set (E (m+1))) m, V.IsUnitBoundary s →
        V.val.map (Prod.map Subtype.val id) =
          ((H m).restrict (planeSubspace P : Set (E (m+1)))).map (fun y => (y, P))

end A056
