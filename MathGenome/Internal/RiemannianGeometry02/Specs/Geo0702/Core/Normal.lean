import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0205
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialJacobi

set_option autoImplicit false

namespace Specs.Geo0702.Core.Normal

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.ExponentialData
  P202.ExponentialJacobiData P202.CurveConnectionData P202.CurvatureData P202.JacobiData
  P202.JacobiVariationData
open Specs.Geo0702.Core.Geodesics

universe u

section
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The intrinsic differential of the fiber exponential, at a velocity in its domain. -/
noncomputable def exponentialDifferentialValue (F : CurveFamily (Phase S)) (p : M)
    (v : {v : TangentSpace S p // (⟨p, v⟩ : Phase S) ∈ exponentialDomain F}) :
    TangentSpace S p →ₗ[ℝ] TangentSpace S (exponentialAtValue F p v) :=
  fiberDifferential S F p v.val

end

def ExponentialDifferentialType := type_of% (@exponentialDifferentialValue.{u})

def ExponentialSmooth : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S),
    let F := riemannianGeodesicFamilyValue g
    IsOpen (exponentialDomain F) ∧
    ManifoldSmoothOn (phaseManifold S).smoothStructure.val S.smoothStructure.val
      (exponential F) (exponentialDomain F)

def ExponentialZero : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M),
    let F := riemannianGeodesicFamilyValue g
    ∃ (h₀ : (⟨p, 0⟩ : Phase S) ∈ exponentialDomain F)
      (hp : exponentialAtValue F p ⟨0, h₀⟩ = p),
      ∀ w : TangentSpace S p,
        castTangent S hp (exponentialDifferentialValue F p ⟨0, h₀⟩ w) = w

def ExponentialFiberStarShaped : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M) (v : TangentSpace S p),
    let F := riemannianGeodesicFamilyValue g
    (⟨p, v⟩ : Phase S) ∈ exponentialDomain F →
    ∀ t ∈ Icc (0 : ℝ) 1, (⟨p, t • v⟩ : Phase S) ∈ exponentialDomain F

def NormalBallExists : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M),
    ∃ (r : ℝ) (U : Set M), isNormalBallValue g (riemannianGeodesicFamilyValue g) p r U

/-- The time-one slice and the maximal radial geodesic have matching domains,
including zero and negative affine scales. -/
def RiemannianExponentialRadial : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M) (v : TangentSpace S p) (t : ℝ),
    let F := riemannianGeodesicFamilyValue g
    (t ∈ (F.interval ⟨p, v⟩).carrier ↔
      (⟨p, t • v⟩ : Phase S) ∈ exponentialDomain F) ∧
    ∀ ht : (⟨p, t • v⟩ : Phase S) ∈ exponentialDomain F,
      exponentialAtValue F p ⟨t • v, ht⟩ = (F.curve ⟨p, v⟩ t).1

def AffineGeodesicReparam : Prop := P202Specs.Geometry.GeodesicIVP.affine_geodesicType.{u}

def MaximalAffineGeodesicReparam : Prop :=
  P202Specs.Geometry.GeodesicIVP.maximal_affineType.{u}

def ExponentialGauss : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M)
    (v : {v : TangentSpace S p //
      (⟨p, v⟩ : Phase S) ∈ exponentialDomain (riemannianGeodesicFamilyValue g)})
    (w : TangentSpace S p),
    let F := riemannianGeodesicFamilyValue g
    let L := exponentialDifferentialValue F p v
    pairing g (exponentialAtValue F p v) (L v.val) (L w) = pairing g p v.val w

/-- The equality at time one is in the actual tangent fiber at the endpoint.
Uniqueness is on the maximal open time interval, where the equation holds. -/
def ExponentialDifferentialJacobi : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S)
    (R : CurvatureTensor S), RepresentsCurvature (leviCivitaConnectionValue g) R →
    ∀ (p : M)
      (v : {v : TangentSpace S p //
        (⟨p, v⟩ : Phase S) ∈ exponentialDomain (riemannianGeodesicFamilyValue g)})
      (w : TangentSpace S p),
    let C := leviCivitaConnectionValue g
    let F := riemannianGeodesicFamilyValue g
    let q := F.curve ⟨p, v.val⟩
    let I := (F.interval ⟨p, v.val⟩).carrier
    ∃ (hp : p = (q 0).1) (J : (t : ℝ) → TangentSpace S (q t).1),
        IsJacobiField C R I q J ∧ J 0 = 0 ∧
        HasCovariantDerivativeAt C (fun t => (q t).1) J 0
          (castTangent S hp w) ∧
        exponentialDifferentialValue F p v w = J 1 ∧
        ∀ K : (t : ℝ) → TangentSpace S (q t).1,
          IsJacobiField C R I q K → K 0 = 0 →
          HasCovariantDerivativeAt C (fun t => (q t).1) K 0
            (castTangent S hp w) →
          ∀ t ∈ I, K t = J t

def RadialJacobiField : Prop :=
  P202Specs.Geometry.ExponentialJacobi.radial_fieldType.{u}

def JacobiInitialValue : Prop := _root_.Specs.Geo0701.C0205.existsUniqueType.{u}

def JacobiGeodesicVariation : Prop := _root_.Specs.Geo0701.C0205.variationJacobiType.{u}

def JacobiVariationRealization : Prop := _root_.Specs.Geo0701.C0205.realizationType.{u}

def JacobiTangentialDecomposition : Prop := _root_.Specs.Geo0701.C0205.decompositionType.{u}

/-- Restrict the field of a variation of open affine geodesics to a compact
segment, keeping the one-sided covariant derivative equations at its ends. -/
def JacobiVariationOnSegment : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    P202.LeviCivitaData.IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
      (hq : IsGeodesicOn S C I.carrier q)
      (U : Set ℝ), IsOpen U →
    ∀ (V : GeodesicVariation C q U)
      (J : (t : ℝ) → TangentSpace S (q t).1), IsVariationField V J →
    ∀ {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I.carrier), Icc a b ⊆ U →
      (restrictSegmentValue C I q hq hab hsub).IsJacobi R (fun t => J t.val)

end Specs.Geo0702.Core.Normal
