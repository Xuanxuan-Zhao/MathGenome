import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HTripod

/-! The equivalences of D01.01, including the condition at a specified basepoint. -/

namespace Geo05.HHyperbolicitySpec

open SegmentSpec HSlimSpec HTripodSpec

universe u

def hyperbolic_iff_exists_uniformTripodFiberBound : Prop :=
  ∀ {X : Type u} [MetricSpace X], Geodesic X →
    (Hyperbolic X ↔ ∃ τ : ℝ, UniformTripodFiberBound X τ)

def hyperbolic_iff_exists_uniform_productInequality : Prop :=
  ∀ {X : Type u} [MetricSpace X], Geodesic X →
    (Hyperbolic X ↔ ∃ κ : ℝ, 0 ≤ κ ∧ ∀ o : X, ProductInequality o κ)

def hyperbolic_iff_exists_fourPoint : Prop :=
  ∀ {X : Type u} [MetricSpace X], Geodesic X →
    (Hyperbolic X ↔ ∃ C : ℝ, FourPoint X C)

def hyperbolic_iff_exists_productInequality : Prop :=
  ∀ {X : Type u} [MetricSpace X], Geodesic X → ∀ o : X,
    (Hyperbolic X ↔ ∃ κ : ℝ, ProductInequality o κ)

/-- A product bound uniform over basepoints gives a four-point error of twice that bound. -/
def fourPoint_of_uniform_productInequality : Prop :=
  ∀ {X : Type u} [MetricSpace X] {κ : ℝ}, 0 ≤ κ →
    (∀ o : X, ProductInequality o κ) → FourPoint X (2 * κ)

/-- The four-point error controls tripod fibers, also when the error is zero. -/
def uniformTripodFiberBound_of_fourPoint : Prop :=
  ∀ {X : Type u} [MetricSpace X], Geodesic X → ∀ {C : ℝ},
    FourPoint X C → UniformTripodFiberBound X (2 * C)

end Geo05.HHyperbolicitySpec
