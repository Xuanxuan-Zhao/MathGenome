import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData

open MeasureTheory Metric
open scoped RealInnerProductSpace
namespace A056.PlanarMinimizersSpec

/-- In an open ball the support is the diameter orthogonal to e,
and the negative open half-ball is occupied up to a null set. -/
def statement : Prop :=
  ∀ {U s : Set (E 2)}, MinimizesPerimeter U s →
    ∀ {μ : Measure U}, IsPerimeterMeasure s μ →
    ∀ x : U, x ∈ μ.support →
      ∃ (r : ℝ) (e : E 2), 0 < r ∧ ball x.val r ⊆ U ∧ ‖e‖ = 1 ∧
        (∀ y ∈ ball x.val r, y ∈ Subtype.val '' μ.support ↔ ⟪e,y - x.val⟫ = 0) ∧
        (∀ᵐ y ∂(euclideanVolume 2).restrict (ball x.val r), y ∈ s ↔ ⟪e,y - x.val⟫ < 0)

end A056.PlanarMinimizersSpec
