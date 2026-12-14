import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LineSuperharmonic
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0504

set_option autoImplicit false

namespace Specs.Geo0701.LineHarmonic

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CurvatureData P202.CompletenessData P202.PolarComparisonData
open Geo0701.WeakLaplacianSpec
open Specs.Geo0701.LocalScalarCalculus Specs.Geo0701.LocalScalar

universe u

/-- The two Busemann functions of the unit minimizing line are negatives of
each other. The forward Busemann function is weakly and classically harmonic. -/
def busemann_harmonicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    2 ≤ n → LengthMetricComplete g →
    ∀ {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
      {R : CurvatureTensor S}, RepresentsCurvature C R → RicciLowerBound g R 0 →
    ∀ {q : ℝ → Phase S}, GeodesicLines.isUnitLineValue g C hC q →
      (LineLimits.busemannValue g q false = -LineLimits.busemannValue g q true) ∧
      weakLaplacianEq g ⊤ (LineLimits.busemannValue g q true) 0 ∧
      ∀ x : M, SmoothAt (S := S) (LineLimits.busemannValue g q true) x ∧
        laplacianValue g C (LineLimits.busemannValue g q true) x = 0

end Specs.Geo0701.LineHarmonic
