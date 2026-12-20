import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PartnerData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.PrescribedIsometry

open SmoothManifolds.AtlasData
open P202.MetricData P202.CompletenessData P202.KillingHopfData P202.LocalDevelopmentData
open Specs.Geo0702.Holonomy.PartnerData

universe u

/-- The prescribed-isometry assertion of Cartan–Ambrose–Hicks. The endpoint
condition uses the transported tangent isometry of every paired broken geodesic.
The global isometry is unique as a map and has the specified value and differential. -/
def PrescribedIsometryType : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [SimplyConnectedSpace M] [SimplyConnectedSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    LengthMetricComplete g → LengthMetricComplete h →
    ∀ {p : M} {q : N} (I : TangentIsometry g h p q),
      AttainableCurvatureAgreement I →
      ∃! F : M ≃ₜ N, IsRiemannianIsometry g h F ∧ HasCenterData F p q I.val

end Specs.Geo0702.Holonomy.PrescribedIsometry
