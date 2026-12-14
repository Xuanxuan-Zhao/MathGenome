import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ProductDistances
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ProductCurvature
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

set_option autoImplicit false

namespace Geo0701Specs.ProductFactor

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.RicciData P202.CompletenessData P202.KillingHopfData

universe u

/-- The manifold factor inherits the connectedness, intrinsic completeness,
and nonnegative Ricci curvature of a Riemannian manifold isometric to the product. -/
def factor_properties : Prop :=
  ∀ {m : ℕ} {N M : Type u} [TopologicalSpace N] [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold m .euclidean N} {g : RiemannianMetric S}
    {P : SmoothManifold (1 + m) .euclidean (ℝ × N)} {h : RiemannianMetric P}
    {A : SmoothManifold (1 + m) .euclidean M} {k : RiemannianMetric A},
    Geo0701Specs.RealProduct.realProductValue S g P h →
    ∀ e : (ℝ × N) ≃ₜ M, IsRiemannianIsometry h k e →
    LengthMetricComplete k →
    ∀ (C : Connection (tangentBundle A)) (R : CurvatureTensor A),
      IsLeviCivita k C → RepresentsCurvature C R →
      (∀ (x : M) (v : TangentSpace A x), 0 ≤ ricci R x v v) →
      ConnectedSpace N ∧ LengthMetricComplete g ∧
        ∀ (D : Connection (tangentBundle S)) (Q : CurvatureTensor S),
          IsLeviCivita g D → RepresentsCurvature D Q →
          ∀ (y : N) (w : TangentSpace S y), 0 ≤ ricci Q y w w

end Geo0701Specs.ProductFactor
