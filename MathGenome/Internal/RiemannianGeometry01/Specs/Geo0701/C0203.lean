import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.FlatLocalEuclidean

set_option autoImplicit false

namespace Specs.Geo0701.C0203

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData P202.FlatData

universe u

/-- C02.03. The curvature of a Riemannian metric vanishes on an open set
exactly when each point has a smooth isometric chart with source in that set. -/
def flat_iff_locallyEuclideanType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (U : Set M), IsOpen U → (FlatOn R U ↔ LocallyEuclideanOn g U)

end Specs.Geo0701.C0203
