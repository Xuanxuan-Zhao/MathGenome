import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Reflection

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.LocalSymmetry

open SmoothManifolds.AtlasData
open P202.MetricData P202.CurvatureData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.Reflection

universe u

/-- Geodesic reflections are isometric on a normal ball at every point
exactly when the Levi–Civita curvature is parallel. -/
def LocalSymmetryIffParallelCurvature : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (R : CurvatureTensor S),
    RepresentsCurvature (leviCivitaConnectionValue g) R →
    ((∀ p : M, HasLocalIsometricReflectionValue g p) ↔
      HasParallelCurvatureValue (leviCivitaConnectionValue g) R)

end Specs.Geo0702.Holonomy.LocalSymmetry
