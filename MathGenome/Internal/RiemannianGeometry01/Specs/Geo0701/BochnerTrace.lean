import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RicciScalarBianchi
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ScalarCalculus
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Boundary

set_option autoImplicit false

namespace Specs.Geo0701.BochnerTrace

open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BoundaryData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
  P202.RicciData P202.ScalarData

universe u

/-- The divergence of the acceleration of a smooth field, with Ricci contracted
in the first curvature input and the vector output. -/
def divergence_accelerationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}, intrinsicBoundary S = ∅ →
    ∀ (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (X : Field S) (p : M),
      let A := pointDerivative C X.val p
      divergence C (C.cov X X) p =
        LinearMap.trace ℝ (TangentSpace S p) (A.comp A) +
          scalarDerivative S (divergence C X) p (X.val p) +
          ricci R p (X.val p) (X.val p)

end Specs.Geo0701.BochnerTrace
