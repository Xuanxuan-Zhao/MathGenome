import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutPolarDomain
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MinimizingIndexForm

/-! The fixed-center part of GEO-07 C02.10, including the closed minimizing
interval and the stability assertion used in its proof. -/
set_option autoImplicit false

namespace Specs.Geo0701.C0210Fixed
open Set
open scoped ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CurvatureData P202.ExponentialData P202.ExponentialJacobiData
  P202.CompletenessData P202.CompleteExponentialData P202.CutTimeData
  P202.CutCriterionData P202.CutPolarData P202.MinimizingIndexData

universe u

/-- The Levi-Civita connection, its curvature and its full maximal family
are available under the source's geometric hypotheses. -/
def complete_geometryType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    LengthMetricComplete g →
    ∃ (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
      (F : CurveFamily (Phase S)), IsLeviCivita g C ∧ RepresentsCurvature C R ∧
      IsMaximalFamily S C F ∧ ∀ p : M, FullExponentialAt F p

abbrev minimizing_intervalType : Prop :=
  P202Specs.Geometry.CutTime.cut_time_intervalType.{u}

abbrev finite_cutType : Prop :=
  P202Specs.Geometry.CutCriterion.finite_cut_criterionType.{u}

abbrev interiorType : Prop :=
  P202Specs.Geometry.CutCriterion.interior_unique_nonconjugateType.{u}

abbrev minimizing_stabilityType : Prop :=
  P202Specs.Geometry.CutCriterion.minimizing_stabilityType.{u}

abbrev cut_time_continuousType : Prop :=
  P202Specs.Geometry.CutPolarDomain.cut_time_continuousType.{u}

abbrev polar_diffeomorphismType : Prop :=
  P202Specs.Geometry.CutPolarDomain.polar_diffeomorphismType.{u}

abbrev distance_regularType : Prop :=
  P202Specs.Geometry.CutPolarDomain.distance_regularType.{u}

/-- On the positive strict polar domain the differential of the exponential
is nonsingular, and the polar radius is the distance from the center. -/
def polar_radiusType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ F : CurveFamily (Phase S), IsMaximalFamily S C F →
    ∀ (p : M) (tv : ℝ × UnitDirection g p), tv ∈ polarDomain g F p →
      Function.Bijective (fiberDifferential S F p (tv.1 • tv.2.val)) ∧
      lengthDistance g p (polarMap g F p tv) = tv.1

/-- A representative of any affine geodesic on an open interval containing
[0,1] agrees there with the radial solution, and its length is its initial
speed. Its endpoint and initial velocity determine whether it minimizes. -/
def affine_segmentType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ F : CurveFamily (Phase S), IsMaximalFamily S C F →
    ∀ (p : M) (w : TangentSpace S p) (I : D13Unified.OpenTimeInterval)
      (α : ℝ → Phase S) (γ : PiecewiseC1Curve S 0 1),
      Icc (0 : ℝ) 1 ⊆ I.carrier → α 0 = ⟨p, w⟩ →
      IsGeodesicOn S C I.carrier α →
      EqOn γ (fun s => (α s).1) (Icc 0 1) →
      EqOn γ (fun s => fiberExponential F p (s • w)) (Icc 0 1) ∧
      γ 0 = p ∧ fiberExponential F p w = γ 1 ∧ length g γ = tangentNorm g p w ∧
      (IsLengthMinimizing g γ ↔ MinimizingInitialVector g F p (γ 1) w)

/-- Minimizing initial vectors parametrize precisely the distinct affine
minimizing geodesics as maps on [0,1]. Different representatives off that
interval do not give different geodesic segments. -/
def minimizing_segmentsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ F : CurveFamily (Phase S), IsMaximalFamily S C F → ∀ p q : M,
      let radial : TangentSpace S p → (Icc (0 : ℝ) 1 → M) :=
        fun w t => fiberExponential F p (t.val • w)
      Function.Injective radial ∧
      BijOn radial {w | MinimizingInitialVector g F p q w}
        {f | ∃ (I : D13Unified.OpenTimeInterval) (α : ℝ → Phase S)
            (γ : PiecewiseC1Curve S 0 1),
          Icc (0 : ℝ) 1 ⊆ I.carrier ∧ IsGeodesicOn S C I.carrier α ∧
          EqOn γ (fun s => (α s).1) (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
          IsLengthMinimizing g γ ∧ ∀ t : Icc (0 : ℝ) 1, f t = γ t.val}

end Specs.Geo0701.C0210Fixed
