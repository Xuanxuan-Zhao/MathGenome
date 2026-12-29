import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData

open MeasureTheory Filter Set
open scoped Topology

namespace A056.UnitPlaneRegularPointSpec

/-- One tangent plane of multiplicity one suffices. View the dilations
on the ambient bundle by extension by zero from their expanding domains. -/
def regular : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {U s : Set (E (m+1))}, MinimizesPerimeter U s →
    ∀ {V : Varifold U m}, V.IsUnitBoundary s →
    ∀ x : U, x ∈ V.M → ∀ (P : G (m+1) m) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i),
      Tendsto r atTop (𝓝 0) →
      VaguelyConverges atTop
        (fun i => (V.rescale x.val (r i) (hr i)).map (Prod.map Subtype.val id))
        (((H m).restrict (planeSubspace P : Set (E (m+1)))).map (fun y => (y, P))) →
      IsSmoothSupportPoint m V.weight x

end A056.UnitPlaneRegularPointSpec
