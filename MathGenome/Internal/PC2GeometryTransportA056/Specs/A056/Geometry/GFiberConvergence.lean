import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

open MeasureTheory Filter Metric
open scoped Topology
universe u v
namespace A056.Geometry.GFiberConvergenceSpec

def fiber_convergence : Prop :=
  ∀ {V : Type u} {W : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (P : ℕ → ConvexBody V) (K : ConvexBody V) (T : V →ₗ[ℝ] W),
    Tendsto P atTop (𝓝 K) →
    volume (frontier (T '' (K : Set V))) = 0 ∧
    (∀ x ∉ T '' (K : Set V), ∀ᶠ m in atTop, {p ∈ P m | T p = x} = ∅) ∧
    (∀ x ∈ interior (T '' (K : Set V)), ∃ r : ℝ, 0 < r ∧
      ∀ᶠ m in atTop, closedBall x r ⊆ T '' (P m : Set V)) ∧
    (∀ᵐ x ∂volume, (x ∈ T '' (K : Set V) →
      ∀ᶠ m in atTop, {p ∈ P m | T p = x}.Nonempty) ∧
      Tendsto (fun m => hausdorffEDist {p ∈ P m | T p = x} {p ∈ K | T p = x})
        atTop (𝓝 0))

end A056.Geometry.GFiberConvergenceSpec
