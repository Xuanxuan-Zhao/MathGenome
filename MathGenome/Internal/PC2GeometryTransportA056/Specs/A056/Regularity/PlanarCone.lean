import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData

open MeasureTheory
open scoped RealInnerProductSpace

namespace A056.PlanarConeSpec

/-- Classification of the nontrivial planar minimizing cones in the proof of 8.13. -/
def conclusion : Prop :=
  ∀ {s : Set (E 2)}, GloballyMinimizesPerimeter s → IsSetCone s →
    0 < perimeter s (Metric.ball 0 1) →
    ∃ e : E 2, ‖e‖ = 1 ∧ s =ᵐ[euclideanVolume 2] {x | ⟪x, e⟫ < 0}

end A056.PlanarConeSpec
