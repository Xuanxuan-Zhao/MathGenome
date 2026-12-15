import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HTripod

/-! The quantitative implications between tripod fibers and the Gromov product in D01.01. -/

namespace Geo05.HProductTripodSpec

universe u

/-- A uniform tripod fiber bound is a product error bound at every basepoint. -/
def productInequality_of_uniformTripodFiberBound : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X → ∀ {τ : ℝ},
    HTripodSpec.UniformTripodFiberBound X τ → ∀ o : X, HSlimSpec.ProductInequality o τ

/-- A product error bound at every basepoint gives a uniform fiber bound of four times the error. -/
def uniformTripodFiberBound_of_productInequality : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X → ∀ {κ : ℝ},
    0 ≤ κ → (∀ o : X, HSlimSpec.ProductInequality o κ) →
    HTripodSpec.UniformTripodFiberBound X (4 * κ)

end Geo05.HProductTripodSpec
