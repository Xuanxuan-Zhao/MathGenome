import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.NoInteriorConjugate

set_option autoImplicit false

namespace Specs.Geo0701.JacobiSegments

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData
  P202.ExponentialJacobiData P202.GeodesicData P202.JacobiData P202.LeviCivitaData
  P202.MetricData P202.NoInteriorConjugateData P202.SecondVariationData
open _root_.D13Unified (OpenTimeInterval)
open Set

universe u

/-- The two equations in the existing segment Jacobi predicate, with the
covariant derivative kept explicit so the extension can preserve it. -/
def SegmentJacobiSystem {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) (γ : ℝ → M) (a b : ℝ)
    (J D : (t : ℝ) → TangentSpace S (γ t)) : Prop :=
  ∀ t ∈ Icc a b,
    HasCovariantDerivativeWithinAt C γ J (Icc a b) t (D t) ∧
    HasCovariantDerivativeWithinAt C γ D (Icc a b) t
      (-(R.val (γ t) (J t) (segmentTangent S γ a b t) (segmentTangent S γ a b t)))

/-- Exactly the closed solutions extend to the open geodesic interval.
Both components agree on the entire closed segment and are unique on the
geodesic interval. -/
def extensionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q →
    ∀ {a b : ℝ}, a < b → Icc a b ⊆ I.carrier →
    ∀ (J D : (t : ℝ) → TangentSpace S (q t).1),
      SegmentJacobiSystem C R (fun t => (q t).1) a b J D ↔
        ∃ K E : (t : ℝ) → TangentSpace S (q t).1,
          (∀ t ∈ I.carrier,
            HasCovariantDerivativeAt C (fun r => (q r).1) K t (E t) ∧
            HasCovariantDerivativeAt C (fun r => (q r).1) E t
              (-(R.val (q t).1 (K t) (q t).2 (q t).2))) ∧
          (∀ t ∈ Icc a b, K t = J t ∧ E t = D t) ∧
          ∀ L F : (t : ℝ) → TangentSpace S (q t).1,
            (∀ t ∈ I.carrier,
              HasCovariantDerivativeAt C (fun r => (q r).1) L t (F t) ∧
              HasCovariantDerivativeAt C (fun r => (q r).1) F t
                (-(R.val (q t).1 (L t) (q t).2 (q t).2))) →
            (∀ t ∈ Icc a b, L t = J t ∧ F t = D t) →
            ∀ t ∈ I.carrier, L t = K t ∧ F t = E t

/-- Both equations depend on the closed traces of the curve and fields,
including their values in the corresponding endpoint fibers. -/
def systemCongrType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) {a b : ℝ} {γ δ : ℝ → M},
    a < b → EqOn γ δ (Icc a b) →
    ∀ {J D : (t : ℝ) → TangentSpace S (γ t)}
      {K E : (t : ℝ) → TangentSpace S (δ t)},
      (∀ t ∈ Icc a b, HEq (J t) (K t)) →
      (∀ t ∈ Icc a b, HEq (D t) (E t)) →
      (SegmentJacobiSystem C R γ a b J D ↔ SegmentJacobiSystem C R δ a b K E)

/-- The segment-field predicate is invariant under equality of both traces. -/
def fieldCongrType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) {a b : ℝ} {γ δ : ℝ → M},
    a < b → EqOn γ δ (Icc a b) →
    ∀ {J : (t : ℝ) → TangentSpace S (γ t)}
      {K : (t : ℝ) → TangentSpace S (δ t)},
      (∀ t ∈ Icc a b, HEq (J t) (K t)) →
      (IsSegmentJacobiField C R γ a b J ↔ IsSegmentJacobiField C R δ a b K)

/-- Segment conjugacy for any representative of the same closed curve trace
agrees with conjugacy along the given open geodesic. -/
def conjugateIffType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q →
    ∀ {a b : ℝ}, ∀ hab : a < b, ∀ hsub : Icc a b ⊆ I.carrier,
    ∀ (γ : ℝ → M), EqOn γ (fun t => (q t).1) (Icc a b) →
      (SegmentConjugate C R γ a b ↔
        ConjugateAlong S C R I q ⟨a, hsub ⟨le_rfl, hab.le⟩⟩
          ⟨b, hsub ⟨hab.le, le_rfl⟩⟩)

end Specs.Geo0701.JacobiSegments
