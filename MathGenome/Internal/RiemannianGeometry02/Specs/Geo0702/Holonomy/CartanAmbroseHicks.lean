import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.GlobalReflections
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PartnerData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Complete
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.CartanAmbroseHicks

open Set
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open P202.MetricData P202.CompletenessData P202.ExponentialData P202.ExponentialJacobiData
open P202.CompleteExponentialData (lengthDistance)
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData
open Specs.Geo0702.Holonomy.Reflection

universe u v

/-- Each broken geodesic has a unique partner on the same mesh. The partner
condition prescribes the image of every initial velocity by prefix transport. -/
def BrokenGeodesicPartners : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [ConnectedSpace N] {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}, LengthMetricComplete h →
    ∀ {p : M} {q : N} (I : TangentIsometry g h p q)
      (γ : Broken (leviCivitaConnectionValue g)), γ.point 0 = p →
      ∃! δ, IsGeodesicPartner I γ δ

/-- Curvature intertwining at the terminal break of every paired broken
geodesic implies existence and uniqueness with the prescribed first-order data. -/
def PrescribedGlobalIsometry : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [SimplyConnectedSpace M] [SimplyConnectedSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    LengthMetricComplete g → LengthMetricComplete h →
    ∀ {p : M} {q : N} (I : TangentIsometry g h p q),
      (∀ (γ : Broken (leviCivitaConnectionValue g))
          (δ : Broken (leviCivitaConnectionValue h)) (k : IsGeodesicPartner I γ δ),
        let x := γ.point (Fin.last γ.pieces)
        let y := δ.point (Fin.last δ.pieces)
        let A := (transportedIsometryValue I γ δ k.source_start k.target_start
          (Fin.last γ.pieces) (Fin.last δ.pieces)).val
        ∀ X Y Z : TangentSpace S x,
          A ((riemannianCurvatureValue g).val x X Y Z) =
            (riemannianCurvatureValue h).val y (A X) (A Y) (A Z)) →
      ∃! F : M ≃ₜ N,
        IsLocalIsometry g h F ∧ IsSmoothMap T S F.symm ∧
        (∀ x y, lengthDistance h (F x) (F y) = lengthDistance g x y) ∧
        (∃ e : F p = q, IsDifferential S T F p
          ((castTangent T e).symm.toLinearMap.comp I.val.toLinearMap))

/-- Parallel curvature extends the reflection at each point to an involutive
isometry that agrees with the exponential reflection on every normal ball. -/
def ParallelCurvatureGlobalReflections : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    LengthMetricComplete g →
    HasParallelCurvatureValue (leviCivitaConnectionValue g) (riemannianCurvatureValue g) →
    ∀ p : M, ∃ s : Diffeomorph S.smoothStructure.val S.smoothStructure.val,
      IsGlobalInvolutiveReflectionValue g p s ∧
      ∀ {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {r : ℝ} {c : ModelChart n .euclidean M},
        IsNormalChart g (riemannianGeodesicFamilyValue g) p E r c →
        EqOn s.toEquiv (geodesicReflectionValue (riemannianGeodesicFamilyValue g) p E c) c.source

end Specs.Geo0702.Holonomy.CartanAmbroseHicks
