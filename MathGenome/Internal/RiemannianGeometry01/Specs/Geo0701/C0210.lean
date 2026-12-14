import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicSegments
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.JointCutContinuity
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityContinuous
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.Klingenberg
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortestClosed

set_option autoImplicit false

namespace Specs.Geo0701.C0210

open Set
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.GeodesicData P202.CompletenessData P202.CompleteExponentialData
  P202.CurveData P202.MinimizingIndexData P202.SecondVariationData P202.CutCriterionData P202.ExponentialData
  P202.CriticalityData
open Geo0701Specs.InjectivityRadius
open _root_.Specs.Geo0701.ConjugateRadius
open _root_.Geo0701.Specs.ClosedGeodesics

universe u

/-- Completeness supplies the full exponential of the Levi–Civita connection. -/
abbrev geometryExists : Prop := C0210Fixed.complete_geometryType.{u}

/-- The connection and curvature are unique. Two maximal families agree,
including both phase components, throughout their identical time domains. -/
def geometryUnique : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C D : Connection (tangentBundle S)) (R T : CurvatureTensor S)
    (F G : CurveFamily (Phase S)),
    IsLeviCivita g C → IsLeviCivita g D →
    RepresentsCurvature C R → RepresentsCurvature D T →
    IsMaximalFamily S C F → IsMaximalFamily S D G →
    C = D ∧ R = T ∧ ∀ w : Phase S,
      (F.interval w).carrier = (G.interval w).carrier ∧
      EqOn (F.curve w) (G.curve w) (F.interval w).carrier

/-- The closed minimizing interval, cut point dichotomy, strict interior
criterion, and the polar description of the regular distance domain. -/
def fixedCenter : Prop :=
  C0210Fixed.minimizing_intervalType.{u} ∧
  C0210Fixed.finite_cutType.{u} ∧
  C0210Fixed.interiorType.{u} ∧
  C0210Fixed.cut_time_continuousType.{u} ∧
  C0210Fixed.polar_diffeomorphismType.{u} ∧
  C0210Fixed.polar_radiusType.{u} ∧
  C0210Fixed.distance_regularType.{u}

/-- Continuity is extended-valued for both the joint cut time and
the attained minimum of cut times in each tangent sphere. -/
def jointAndPointwise : Prop :=
  Geo0701Specs.JointCutContinuity.positiveType.{u} ∧
  Geo0701Specs.JointCutContinuity.continuousType.{u} ∧
  PointwiseInjectivity.diffeoBallIffLeCutTime.{u} ∧
  PointwiseInjectivity.injAtMinimum.{u} ∧
  Geo0701Specs.InjectivityContinuous.continuousType.{u}

/-- One-sided affine geodesics admit open extensions with the same phase
on their closed segment, and admit piecewise C¹ representatives. -/
def affineConversion : Prop :=
  GeodesicSegments.affine_iff_extensionType.{u} ∧
  GeodesicSegments.piecewise_representativeType.{u} ∧
  GeodesicSegments.piecewise_lengthType.{u}

/-- The minimizing vectors parametrize the one-sided affine minimizers
with the common affine parametrization on [0,1]. Distinctness is measured
on the closed interval, independently of representatives outside it. -/
def affineMinimizers : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ F : CurveFamily (Phase S), IsMaximalFamily S C F → ∀ p q : M,
    let radial : TangentSpace S p → (Icc (0 : ℝ) 1 → M) :=
      fun w t => fiberExponential F p (t.val • w)
    Function.Injective radial ∧
    BijOn radial {w | MinimizingInitialVector g F p q w}
      {f | ∃ γ : PiecewiseC1Curve S 0 1,
        IsAffineGeodesicSegment C γ 0 1 ∧ γ 0 = p ∧ γ 1 = q ∧
        IsLengthMinimizing g γ ∧ ∀ t : Icc (0 : ℝ) 1, f t = γ t.val}

/-- On a compact manifold the global injectivity radius is a positive
attained minimum and satisfies Klingenberg's formula. -/
def compactFormula : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    ∀ (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
      (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
      (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F),
    0 < injValue g F ∧
    IsLeast (range (injAtValue g F)) (injValue g F) ∧
    injValue g F = min (conjValue S g C hC R hR F hF) (ell g C / 2)

/-- In the strict case a smooth closed geodesic realizes twice the
injectivity radius, which is the shortest closed-geodesic length. -/
def strictRealization : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    ∀ (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
      (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
      (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F),
    injValue g F < conjValue S g C hC R hR F hF →
    ell g C = 2 * injValue g F ∧
    ∃ (P : ℝ) (q : ℝ → Phase S),
      isUnitClosedGeodesic g C P q ∧ SmoothCurveOn S (fun t => (q t).1) univ ∧
      ENNReal.ofReal (closedGeodesicLength g P q) = ell g C

/-- A finite shortest-length infimum is attained regardless of the
comparison with the conjugate radius. -/
abbrev shortestRealization : Prop := ShortestClosed.existsShortestType.{u}

end Specs.Geo0701.C0210
