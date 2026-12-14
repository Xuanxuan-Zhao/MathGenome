import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.JacobiVariation

set_option autoImplicit false

namespace Specs.Geo0701.C0205

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  P202.ConnectionData P202.MetricData P202.CurveConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CurvatureData P202.JacobiData P202.JacobiVariationData
open Set

universe u

/-- The field of a smooth variation through affine geodesics satisfies the
Jacobi equation with both covariant derivatives witnessed. -/
def variationJacobiType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (U : Set ℝ), IsOpen U → ∀ (q : ℝ → Phase S)
      (V : GeodesicVariation C q U) (J : (t : ℝ) → TangentSpace S (q t).1),
      IsVariationField V J → IsJacobiField C R U q J

/-- Arbitrary initial values determine one field on the whole geodesic interval. -/
def existsUniqueType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q →
    ∀ t₀ ∈ I.carrier, ∀ u w : TangentSpace S (q t₀).1,
      ∃ J : (t : ℝ) → TangentSpace S (q t).1,
        IsJacobiField C R I.carrier q J ∧ J t₀ = u ∧
        HasCovariantDerivativeAt C (fun t => (q t).1) J t₀ w ∧
        ∀ K : (t : ℝ) → TangentSpace S (q t).1,
          IsJacobiField C R I.carrier q K → K t₀ = u →
          HasCovariantDerivativeAt C (fun t => (q t).1) K t₀ w →
          ∀ t ∈ I.carrier, K t = J t

/-- A single smooth geodesic variation realizes the given field on an open
neighborhood of the entire compact segment, including its endpoints. -/
def realizationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q →
    ∀ J : (t : ℝ) → TangentSpace S (q t).1, IsJacobiField C R I.carrier q J →
    ∀ a b : ℝ, a ≤ b → Icc a b ⊆ I.carrier →
      ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧ U ⊆ I.carrier ∧
        ∃ V : GeodesicVariation C q U, IsVariationField V J

/-- Along a nonconstant geodesic the projection is an affine multiple of the
velocity, and its orthogonal complement is itself a Jacobi field. -/
def decompositionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q → NonconstantOn I.carrier q →
    ∀ J : (t : ℝ) → TangentSpace S (q t).1,
      IsJacobiField C R I.carrier q J →
      (∃ a b : ℝ, ∀ t ∈ I.carrier,
        tangentialPart g q J t = (a + b * t) • (q t).2) ∧
      IsJacobiField C R I.carrier q (tangentialPart g q J) ∧
      IsJacobiField C R I.carrier q (normalPart g q J) ∧
      ∀ t ∈ I.carrier, pairing g (q t).1 (normalPart g q J t) (q t).2 = 0

end Specs.Geo0701.C0205
