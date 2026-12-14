import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedGeodesics
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FreeLoops
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicCriticalityCorners
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SecondVariation

set_option autoImplicit false

namespace Geo0701.Specs.ClosedIndex

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CriticalityData P202.CurvatureData P202.GeodesicData
  P202.LeviCivitaData P202.MetricData P202.SecondVariationData
open Geo0701.FreeLoops.Specs
open Set unitInterval

universe u

/-- A unit-speed closed geodesic realizing the minimum length in its free
homotopy class has nonnegative index on every smooth periodic field. Here
the length of the unit-speed geodesic over the given period is its period. -/
def index_nonnegType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C → ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ (L : ℝ) (q : ℝ → Phase S),
      ClosedGeodesics.isUnitClosedGeodesic g C L q →
      ∀ (α : Loop M), (∀ t : I, α.2 t = (q (L * (t : ℝ))).1) →
      (∀ β : Loop M, freelyHomotopic α β → ENNReal.ofReal L ≤ length g β) →
      ∀ (V : (t : ℝ) → TangentSpace S (q t).1),
        SmoothFieldAlongOn S (fun t => (q t).1) V (Icc 0 L) →
        Function.Periodic (fun t => (⟨(q t).1, V t⟩ : Phase S)) L →
        0 ≤ indexForm g C R (fun t => (q t).1) 0 L V V

end Geo0701.Specs.ClosedIndex
