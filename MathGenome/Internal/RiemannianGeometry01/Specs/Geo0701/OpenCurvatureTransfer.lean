import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenIsometry
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurvatureAlgebra

set_option autoImplicit false

namespace Geo0701.Specs.OpenCurvatureTransfer

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.Geometry.KillingHopf.Transport

universe u v

/-- The actual differential of an open isometry takes an independent pair to
an independent pair with the same ambient sectional curvature. -/
def sectionalCurvature_eqType : Prop :=
  ∀ {n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {U : Set M} {V : Set N} {f : M → N} {j : N → M},
    OpenIsometry.OpenIsometryValue g h U V f j →
    ∀ (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T)),
      IsLeviCivita g C → IsLeviCivita h D →
    ∀ (R : CurvatureTensor S) (Q : CurvatureTensor T),
      RepresentsCurvature C R → RepresentsCurvature D Q →
    ∀ (p : M), p ∈ U →
    ∀ (L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p)),
      CrossDifferential S T f p L →
    ∀ (a b : TangentSpace S p) (hab : LinearIndependent ℝ ![a, b]),
      ∃ hImage : LinearIndependent ℝ ![L a, L b],
        sectionalCurvature g R p a b hab = sectionalCurvature h Q (f p) (L a) (L b) hImage

end Geo0701.Specs.OpenCurvatureTransfer
