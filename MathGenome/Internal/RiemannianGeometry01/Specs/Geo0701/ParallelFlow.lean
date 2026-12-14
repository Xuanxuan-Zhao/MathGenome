import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.HopfRinow
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ScalarCalculus

set_option autoImplicit false

namespace Specs.Geo0701.ParallelFlow

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData SmoothManifolds.IntegralCurveData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
  P202.CompletenessData P202.ScalarData P202.GeodesicData
open Set

universe u

/-- A global flow of the gradient, with its actual phase lift and its
action on the potential. The family uses the original tangent-bundle
integral-curve predicate and the product-chart smoothness of P104. -/
structure IsGlobalGradientFlow {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (b : GlobalSmooth S)
    (F : CurveFamily M) : Prop where
  maximal : SmoothManifolds.MaximalFlowData.IsMaximalFamily
    (originalField S (gradient g b)) F
  global_domain : ∀ x, (F.interval x).carrier = univ
  smooth : ∀ z, FlowSmoothAt S F z
  initial : ∀ x, F.curve x 0 = x
  add_time : ∀ (x : M) (s t : ℝ), F.curve x (s + t) = F.curve (F.curve x s) t
  translate_potential : ∀ (x : M) (t : ℝ), b.val (F.curve x t) = b.val x + t
  geodesic : ∀ x, IsGeodesicOn S C univ
    (fun t => (⟨F.curve x t, (gradient g b).val (F.curve x t)⟩ : Phase S))
  unit_velocity : ∀ (x : M) (t : ℝ),
    tangentNorm g (F.curve x t) ((gradient g b).val (F.curve x t)) = 1
  unique_curve : ∀ (x : M) (η : ℝ → M) (s : ℝ),
    IsIntegralCurveOn (originalField S (gradient g b)) univ η →
    η s = F.curve x s → ∀ t, η t = F.curve x t

/-- A smooth potential with unit parallel gradient on a complete connected
Riemannian manifold gives a global flow by unit geodesics. -/
def global_gradient_flowType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    LengthMetricComplete g → ∀ (b : GlobalSmooth S),
    (∀ p, tangentNorm g p ((gradient g b).val p) = 1) →
    (∀ Y : Field S, C.cov Y (gradient g b) = 0) →
    ∃ F : CurveFamily M, IsGlobalGradientFlow S g C b F

end Specs.Geo0701.ParallelFlow
