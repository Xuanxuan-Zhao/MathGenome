import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0401
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ScalarShapeRigidity

set_option autoImplicit false

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.ExponentialData P202.CutTimeData P202.CompletenessData
  P202.CompleteExponentialData P202.ConstantCurvaturePolarData P202.PolarComparisonData
open Specs.Geo0701.LocalScalar

namespace Specs.Geo0701.TracePolarRigidity

universe u

/-- On the punctured open ball, trace equality determines the full pullback
in geodesic polar coordinates. The metric on the angular space is the
restriction of the metric at the center to the orthogonal complement of v. -/
def polar_metricType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (k r : ℝ), RicciLowerBound g R k →
      0 < r → ENNReal.ofReal r ≤ ModelFunctions.bValue k →
      (∀ v : UnitDirection g p, ENNReal.ofReal r ≤ cutTime g F p v) →
      (∀ (v : UnitDirection g p) (t : ℝ), 0 < t → t < r →
        laplacianValue g C (lengthDistance g p) (fiberExponential F p (t • v.val)) =
          ((n - 1 : ℕ) : ℝ) * ModelFunctions.comparisonCotangentValue k t) →
      ∀ (v : UnitDirection g p) (t : ℝ), 0 < t → t < r →
      ∀ (a b : ℝ) (w z : TangentSpace S p),
        pairing g p w v.val = 0 → pairing g p z v.val = 0 →
        pairing g (fiberExponential F p (t • v.val))
          (polarDifferential F p t v.val a w) (polarDifferential F p t v.val b z) =
          a * b + ModelFunctions.sValue k t ^ 2 * pairing g p w z

end Specs.Geo0701.TracePolarRigidity
