import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.CompactMinimum
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConjugateRadius
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PeriodicFlow

set_option autoImplicit false

namespace Specs.Geo0701.DoubleMinimum

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
  P202.GeodesicData
open Geo0701Specs.InjectivityRadius
open Specs.Geo0701.ConjugateRadius
open Geo0701.Specs.ClosedGeodesics

universe u

/-- Below the conjugate radius, twice the global injectivity radius is
the length of a nonconstant unit-speed closed geodesic on a compact manifold. -/
def closedGeodesicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    ∀ (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
      (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
      (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F),
      injValue g F < conjValue S g C hC R hR F hF →
      let L := 2 * (injValue g F).toReal
      ∃ q : ℝ → Phase S, isUnitClosedGeodesic g C L q ∧ closedGeodesicLength g L q = L

end Specs.Geo0701.DoubleMinimum
