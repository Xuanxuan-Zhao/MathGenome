import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurvatureAlgebra
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.DoubleCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option autoImplicit false

namespace Geo0701.D0310.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.OrientationData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData

universe u

/-- D03.10, Synge's theorem. Positive sectional curvature is evaluated using
the curvature tensor of the metric's Levi-Civita connection. -/
def syngeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}, 2 ≤ n →
    ∀ g : RiemannianMetric S,
      (∃ (C : Connection (tangentBundle S)) (R : CurvatureTensor S),
        IsLeviCivita g C ∧ RepresentsCurvature C R ∧
          ∀ (p : M) (X Y : TangentSpace S p) (hXY : LinearIndependent ℝ ![X, Y]),
            0 < sectionalCurvature g R p X Y hXY) →
      (Even n → Nonempty (Orientation S) → SimplyConnectedSpace M) ∧
      (Odd n → Nonempty (Orientation S))

end Geo0701.D0310.Specs
