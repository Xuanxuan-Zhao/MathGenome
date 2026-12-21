import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ParallelCurvatureTransport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.CartanAmbroseHicks
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanSphericalModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open P202.MetricData P202.CompletenessData P202.KillingHopfData
open P202.CompleteExponentialData (lengthDistance)
open P202.ExponentialJacobiData (castTangent)
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData
open Specs.Geo0702.Holonomy.Reflection
open Specs.GeoEleven.ParallelCurvatureTransport

namespace Specs.GeoEleven.ParallelCurvatureIsometry

universe u v

/-- The parallel-curvature specialization of Cartan–Ambrose–Hicks, in its
original same-universe interface, with the prescribed first jet. -/
def sameUniverseType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [SimplyConnectedSpace M] [SimplyConnectedSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    LengthMetricComplete g → LengthMetricComplete h →
    HasParallelCurvatureValue (leviCivitaConnectionValue g) (riemannianCurvatureValue g) →
    HasParallelCurvatureValue (leviCivitaConnectionValue h) (riemannianCurvatureValue h) →
    ∀ {p : M} {q : N} (I : TangentIsometry g h p q),
      Intertwines ((riemannianCurvatureValue g).val p) ((riemannianCurvatureValue h).val q) I.val →
      ∃! F : M ≃ₜ N,
        IsLocalIsometry g h F ∧ IsSmoothMap T S F.symm ∧
        (∀ x y, lengthDistance h (F x) (F y) = lengthDistance g x y) ∧
        (∃ e : F p = q, SmoothManifolds.DifferentialData.IsDifferential S T F p
          ((castTangent T e).symm.toLinearMap.comp I.val.toLinearMap))

/-- Cross-universe formulation. The common dimension is forced by the
linear isomorphism of the tangent spaces at the marked points. -/
def extensionType : Prop :=
  ∀ {n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [SimplyConnectedSpace M] [SimplyConnectedSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    LengthMetricComplete g → LengthMetricComplete h →
    HasParallelCurvatureValue (leviCivitaConnectionValue g) (riemannianCurvatureValue g) →
    HasParallelCurvatureValue (leviCivitaConnectionValue h) (riemannianCurvatureValue h) →
    ∀ {p : M} {q : N} (I : TangentIsometry g h p q),
      Intertwines ((riemannianCurvatureValue g).val p) ((riemannianCurvatureValue h).val q) I.val →
      ∃! F : M ≃ₜ N, ∃ K : CrossIsometry S T g h, K.homeomorph = F ∧
        ∃ e : K.homeomorph p = q, (castTangent T e).toLinearMap.comp (K.linear p) =
          I.val.toLinearMap

/-- A complete simply connected flat manifold is isometric to the full
Euclidean space of its dimension with the standard constant metric. -/
def flatType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    LengthMetricComplete g →
    (∀ p, (riemannianCurvatureValue g).val p = 0) →
    Nonempty (CrossIsometry S (P202.Geometry.EuclideanSphericalModels.euclideanManifold n)
      g (P202.Geometry.EuclideanSphericalModels.euclideanMetric n))

end Specs.GeoEleven.ParallelCurvatureIsometry
