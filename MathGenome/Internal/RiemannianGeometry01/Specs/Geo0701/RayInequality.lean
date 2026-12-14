import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions
import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option autoImplicit false

open scoped ContDiff ENNReal
open Set MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.CompletenessData P202.RicciData P202.CutTimeData
open Geo0701Specs.RadialData (radialDensity)

namespace Specs.Geo0701.RayInequality

universe u

/-- The ray inequality in C05.01 with absolute integrability at the center and
the finite endpoint. The capped cut time also covers rays with infinite cut time. -/
def rayInequalityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    2 ≤ n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (k : ℝ), (∀ (x : M) (w : TangentSpace S x),
      ((n - 1 : ℕ) : ℝ) * k * pairing g x w w ≤ ricci R x w w) →
    ∀ (p : M) (v : UnitDirection g p) (L : ℝ),
    0 < L → ENNReal.ofReal L < ModelFunctions.bValue k →
    ∀ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ (Icc 0 L) → (∀ t ∈ Icc 0 L, 0 ≤ ψ t) →
      let T := (min (ENNReal.ofReal L) (cutTime g F p v)).toReal
      let j := radialDensity g F p v
      let c := ModelFunctions.comparisonCotangentValue k
      IntervalIntegrable (fun t => deriv ψ t * j t) volume 0 T ∧
      IntervalIntegrable (fun t => ψ t * c t * j t) volume 0 T ∧
      -(∫ t in 0..T, deriv ψ t * j t) ≤
        ((n - 1 : ℕ) : ℝ) * ∫ t in 0..T, ψ t * c t * j t

end Specs.Geo0701.RayInequality
