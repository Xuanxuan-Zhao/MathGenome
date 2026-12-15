import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HChainMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Visual metrics on the ray boundary in D01.05. -/

namespace Geo05.HVisualSpec

open Classical
open scoped ENNReal

universe u

variable {X : Type u} [MetricSpace X] {o : X}

/-- The extended product computed from a fixed representative of each class. -/
noncomputable abbrev rayProduct (r : RayClassSpec.RayBoundary o → SegmentSpec.GeodesicRay o)
    (ξ η : RayClassSpec.RayBoundary o) : ℝ≥0∞ :=
  HMixedProductsSpec.extendedGromovProduct o (.inr (r ξ)) (.inr (r η))

/-- The charge of a boundary link is zero for equal endpoints. -/
noncomputable def visualCost (r : RayClassSpec.RayBoundary o → SegmentSpec.GeodesicRay o)
    (a : ℝ) (ξ η : RayClassSpec.RayBoundary o) : ℝ :=
  if ξ = η then 0 else Real.exp (-a * (rayProduct r ξ η).toReal)

def visualCostType :=
  ∀ {X : Type u} [MetricSpace X] {o : X},
    (RayClassSpec.RayBoundary o → SegmentSpec.GeodesicRay o) →
    ℝ → RayClassSpec.RayBoundary o → RayClassSpec.RayBoundary o → ℝ

/-- The metric is the chain metric, has the prescribed topology, and has the
stated two-sided comparison with the exponential of the chosen ray product. -/
def IsVisualMetric (r : RayClassSpec.RayBoundary o → SegmentSpec.GeodesicRay o)
    (a : ℝ) (m : MetricSpace (RayClassSpec.RayBoundary o)) : Prop :=
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      EndpointSpaceSpec.boundaryTopology o ∧
    (∀ ξ η, m.toDist.dist ξ η = HChainMetricSpec.chainDistance (visualCost r a) ξ η) ∧
    ∀ ξ η, ξ ≠ η →
      rayProduct r ξ η < ⊤ ∧
      (1 / 2 : ℝ) * Real.exp (-a * (rayProduct r ξ η).toReal) ≤ m.toDist.dist ξ η ∧
      m.toDist.dist ξ η ≤ Real.exp (-a * (rayProduct r ξ η).toReal)

def visualMetric_of_exp_sq_le_two : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] (o : X),
    HSlimSpec.Hyperbolic X →
    ∀ (r : RayClassSpec.RayBoundary o → SegmentSpec.GeodesicRay o),
      (∀ ξ, RayClassSpec.rayClass (r ξ) = ξ) →
      ∀ (κ a : ℝ), HSlimSpec.ProductInequality o κ →
        0 < a → Real.exp (a * κ) ^ 2 ≤ 2 →
        ∃ m : MetricSpace (RayClassSpec.RayBoundary o), IsVisualMetric r a m

def exists_visualMetrics : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] (o : X),
    HSlimSpec.Hyperbolic X →
    ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ (r : RayClassSpec.RayBoundary o → SegmentSpec.GeodesicRay o),
        (∀ ξ, RayClassSpec.rayClass (r ξ) = ξ) →
        ∀ a : ℝ, 0 < a → a ≤ a₀ →
          ∃ m : MetricSpace (RayClassSpec.RayBoundary o), IsVisualMetric r a m

end Geo05.HVisualSpec
