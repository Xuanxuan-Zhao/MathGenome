import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenIsometry

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.CurvatureNaturality

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
  P202.CurvatureData P202.SecondBianchiData
open P202.Geometry.KillingHopf.Transport (CrossDifferential)
open Geo0701.Specs.OpenIsometry (OpenIsometryValue)

universe u

/-- Naturality on open sets, stated using the ambient tangent spaces and tensors. -/
def OpenIsometryCurvatureNaturality : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {C : Connection (tangentBundle S)} {K : Connection (tangentBundle T)},
    IsLeviCivita g C → IsLeviCivita h K →
    ∀ {R : CurvatureTensor S} {Q : CurvatureTensor T},
    RepresentsCurvature C R → RepresentsCurvature K Q →
    ∀ {U : Set M} {V : Set N} {f : M → N} {j : N → M},
    OpenIsometryValue g h U V f j →
    ∀ (p : M), p ∈ U →
    ∀ (L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p)),
    CrossDifferential S T f p L →
    (∀ x y z, L (R.val p x y z) = Q.val (f p) (L x) (L y) (L z)) ∧
    (∀ d x y z, L (covariantDerivative C R p d x y z) =
      covariantDerivative K Q (f p) (L d) (L x) (L y) (L z))

/-- An open isometry with differential minus the identity at a fixed point
forces the ambient curvature derivative to vanish there. -/
def CurvatureDerivativeZeroAtReflection : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)}, IsLeviCivita g C →
    ∀ {R : CurvatureTensor S}, RepresentsCurvature C R →
    ∀ {U V : Set M} {f j : M → M}, OpenIsometryValue g g U V f j →
    ∀ (p : M), p ∈ U → ∀ (hp : f p = p)
      (L : TangentSpace S p →ₗ[ℝ] TangentSpace S (f p)),
      CrossDifferential S S f p L →
      (∀ v, cast (congrArg (TangentSpace S) hp) (L v) = -v) →
      covariantDerivative C R p = 0

end Specs.Geo0702.Holonomy.CurvatureNaturality
