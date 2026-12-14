import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions

set_option autoImplicit false

namespace Specs.Geo0701.FullRegularBall

open Set MeasureTheory
open scoped ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.CompletenessData P202.CutTimeData P202.PolarVolumeData

universe u

/-- Every nonempty open subset of the metric unit sphere has positive angular measure. -/
def sphere_measure_posType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    ∀ (p : M) (U : Set (UnitDirection g p)),
      IsOpen U → U.Nonempty → 0 < sphereMeasure g p U

/-- The almost-everywhere density identity implies regularity throughout the
open polar ball and the pointwise density identity there. -/
def full_regular_ballType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ Rm : CurvatureTensor S, RepresentsCurvature C Rm →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (k R : ℝ), 0 < R → ENNReal.ofReal R < ModelFunctions.bValue k →
      (∀ᵐ tv ∂(volume.restrict (Ioo (0 : ℝ) R)).prod (sphereMeasure g p),
        truncatedDensity g F p tv = ModelFunctions.sValue k tv.1 ^ (n - 1)) →
      (∀ v : UnitDirection g p, ENNReal.ofReal R ≤ cutTime g F p v) ∧
      (∀ t ∈ Ioo (0 : ℝ) R, ∀ v : UnitDirection g p,
        radialDensity g F p (t, v) = ModelFunctions.sValue k t ^ (n - 1))

end Specs.Geo0701.FullRegularBall
