import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SignCover

/-! Lifting and intrinsic distance for the antipodal Riemannian covering. -/

set_option autoImplicit false

namespace JointGeometry.SignQuotientSpecs.Expected

open Set
open JointGeometry.SpaceFormSpecs JointGeometry.SignCoverSpecs
open SmoothManifolds.AtlasData
open P202.SpaceFormData (EuclideanModel SphericalModel)
open P202.ConnectionData P202.MetricData P202.CurveData
open P202.GeodesicData P202.LeviCivitaData

/-- A continuous interval path lifts uniquely with its chosen initial representative. -/
def lift_pathType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    ∀ (_cover : IsSignCover B Q g) {a b : ℝ} (hab : a ≤ b)
    (c : C(Icc a b, SphereSignQuotient n)) (p : Sphere n),
    sphereSignProjection p = c ⟨a, left_mem_Icc.mpr hab⟩ →
    ∃! d : C(Icc a b, Sphere n),
      d ⟨a, left_mem_Icc.mpr hab⟩ = p ∧ sphereSignProjection ∘ d = c

/-- Lifting preserves the piecewise C¹ class, the time interval and the length. -/
def lift_piecewiseType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    ∀ (_cover : IsSignCover B Q g) {a b : ℝ} (c : PiecewiseC1Curve Q a b) (p : Sphere n),
    sphereSignProjection p = c a →
    ∃ d : PiecewiseC1Curve B.manifold a b,
      d a = p ∧ EqOn (sphereSignProjection ∘ d) c (Icc a b) ∧
      length (sphereMetric B) d = length g c

/-- Projecting the entire parameterized curve preserves piecewise C¹ regularity and length. -/
def projection_lengthType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    ∀ (_cover : IsSignCover B Q g) {a b : ℝ} (d : PiecewiseC1Curve B.manifold a b),
    ∃ c : PiecewiseC1Curve Q a b,
      (∀ t, c t = sphereSignProjection (d t)) ∧ length g c = length (sphereMetric B) d

/-- Local geodesicity of a lifted phase is equivalent to that of its projection. -/
def geodesic_iffType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    ∀ (cover : IsSignCover B Q g) (K : Connection (tangentBundle Q)),
    IsLeviCivita g K → ∀ (J : D13Unified.OpenTimeInterval) (d : ℝ → Phase B.manifold),
    ContinuousOn (fun t => (d t).1) J.carrier →
    (IsGeodesicOn B.manifold B.connection J.carrier d ↔
      IsGeodesicOn Q K J.carrier (fun t =>
        ⟨sphereSignProjection (d t).1, SmoothManifolds.differential B.manifold Q
          sphereSignProjection cover.covering.2.1 (d t).1 (d t).2⟩))

/-- A geodesic on the entire real line lifts with its actual tangent phase. -/
def lift_completeType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    ∀ (cover : IsSignCover B Q g)
    (K : Connection (tangentBundle Q)) (c : ℝ → Phase Q) (p : Sphere n),
    IsLeviCivita g K → IsGeodesicOn Q K univ c → sphereSignProjection p = (c 0).1 →
    ∃ d : ℝ → Phase B.manifold,
      (d 0).1 = p ∧ IsGeodesicOn B.manifold B.connection univ d ∧
      ∀ t, (⟨sphereSignProjection (d t).1, SmoothManifolds.differential B.manifold Q
        sphereSignProjection cover.covering.2.1 (d t).1 (d t).2⟩ : Phase Q) = c t

/-- Complete unit-speed geodesics lift from either representative of the initial point.
The displayed relation preserves the entire phase, including the actual velocity. -/
def lift_geodesicType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    ∀ (cover : IsSignCover B Q g)
    (K : Connection (tangentBundle Q)) (c : ℝ → Phase Q) (p : Sphere n),
    IsCompleteUnitSpeedGeodesic g K c → sphereSignProjection p = (c 0).1 →
    ∃ d : ℝ → Phase B.manifold,
      (d 0).1 = p ∧ IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection d ∧
      ∀ t, (⟨sphereSignProjection (d t).1, SmoothManifolds.differential B.manifold Q
        sphereSignProjection cover.covering.2.1 (d t).1 (d t).2⟩ : Phase Q) = c t

/-- The two possible terminal lifts account for the minimum. -/
def distance_minType : Prop :=
  ∀ {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q},
    ∀ (_hn : 2 ≤ n) (_cover : IsSignCover B Q g) (p q : Sphere n),
    lengthDistance g (sphereSignProjection p) (sphereSignProjection q) =
      min (lengthDistance (sphereMetric B) p q) (lengthDistance (sphereMetric B) p (-q))

end JointGeometry.SignQuotientSpecs.Expected
