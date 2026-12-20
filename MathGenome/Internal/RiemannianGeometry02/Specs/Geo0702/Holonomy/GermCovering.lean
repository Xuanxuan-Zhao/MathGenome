import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.AttainableGerms
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Complete
import Mathlib.Topology.Connected.PathConnected

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.GermCovering

open SmoothManifolds.AtlasData
open P202.MetricData P202.CompletenessData
open Specs.Geo0702.Holonomy.PartnerData
open Specs.Geo0702.Holonomy.AttainableGerms

universe u

/-- With complete connected source and target and the endpoint curvature hypothesis,
the attainable local-isometry germs form a path-connected covering of the source. -/
def AttainableGermCovering : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ConnectedSpace M] [ConnectedSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    LengthMetricComplete g → LengthMetricComplete h →
    ∀ {p : M} {q : N} (I : TangentIsometry g h p q),
    AttainableCurvatureAgreement I →
    letI := attainableGermTopologyValue I
    IsCoveringMap (attainableGermProjectionValue (I := I)) ∧
      Function.Surjective (attainableGermProjectionValue (I := I)) ∧
      PathConnectedSpace (attainableGermSpaceValue I)

end Specs.Geo0702.Holonomy.GermCovering
