import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.RadialJacobi
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LocalSpaceFormDevelopment

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.RadialIsometry

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.CurvatureData
  P202.ExponentialData P202.ExponentialJacobiData P202.LocalDevelopmentData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.RadialJacobi

universe u

/-- Transport the initial map along the maximal geodesics with velocities
(a) and (A a). Only times in both geodesics' domains are used. -/
noncomputable def radialMap {n : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (x : M) (y : N) (A : TangentSpace S x ≃ₗ[ℝ] TangentSpace T y)
    (a : TangentSpace S x) (t : ℝ) :
    TangentSpace S ((riemannianGeodesicFamilyValue g).curve ⟨x, a⟩ t).1 ≃ₗ[ℝ]
      TangentSpace T ((riemannianGeodesicFamilyValue h).curve ⟨y, A a⟩ t).1 :=
  let C := leviCivitaConnectionValue g
  let D := leviCivitaConnectionValue h
  let F := riemannianGeodesicFamilyValue g
  let G := riemannianGeodesicFamilyValue h
  let hF : IsMaximalFamily S C F := Classical.choose_spec (Geo0701.C0105.family_exists S C)
  let hG : IsMaximalFamily T D G := Classical.choose_spec (Geo0701.C0105.family_exists T D)
  let e := initialIdentification S C F hF x a
  let f := initialIdentification T D G hG y (A a)
  transportedMap C D (F.interval ⟨x, a⟩) (G.interval ⟨y, A a⟩)
    (F.curve ⟨x, a⟩) (G.curve ⟨y, A a⟩)
    (hF ⟨x, a⟩).2.2.1 (hG ⟨y, A a⟩).2.2.1
    (hF ⟨x, a⟩).1 (hG ⟨y, A a⟩).1 ((e.symm.trans A).trans f) t

def RadialDevelopmentIsometry : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (R : CurvatureTensor S) (Q : CurvatureTensor T)
    (_hR : RepresentsCurvature (leviCivitaConnectionValue g) R)
    (_hQ : RepresentsCurvature (leviCivitaConnectionValue h) Q)
    (x : M) (y : N) (A : TangentSpace S x ≃ₗ[ℝ] TangentSpace T y),
    (∀ a b, pairing h y (A a) (A b) = pairing g x a b) →
    let F := riemannianGeodesicFamilyValue g
    let G := riemannianGeodesicFamilyValue h
    ∀ (E : TangentSpace S x ≃ₗ[ℝ] Euclidean n), IsOrthonormalCoordinates g x E →
    ∀ (r : ℝ) (d : ModelChart n .euclidean M), IsNormalChart g F x E r d →
    (∀ a : TangentSpace S x, tangentNorm g x a < r →
      (⟨y, A a⟩ : Phase T) ∈ exponentialDomain G) →
    (∀ (a : TangentSpace S x), tangentNorm g x a < r →
      ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ v w z : TangentSpace S (F.curve ⟨x, a⟩ t).1,
        let L := radialMap g h x y A a t
        L (R.val (F.curve ⟨x, a⟩ t).1 v w z) =
          Q.val (G.curve ⟨y, A a⟩ t).1 (L v) (L w) (L z)) →
    let f := development G x y A E d
    IsLocalIsometryOn g h f d.source ∧ HasCenterData f x y A ∧
    ∀ (a : TangentSpace S x), tangentNorm g x a < r →
      let p := fiberExponential F x a
      ∃ e : f p = fiberExponential G y (A a),
        IsDifferential S T f p
          ((castTangent T e).symm.toLinearMap.comp (radialMap g h x y A a 1).toLinearMap)

end Specs.Geo0702.Holonomy.RadialIsometry
