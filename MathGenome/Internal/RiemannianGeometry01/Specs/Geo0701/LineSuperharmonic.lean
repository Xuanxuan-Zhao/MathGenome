import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LineLimits
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0501

set_option autoImplicit false

namespace Specs.Geo0701.LineSuperharmonic

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CurvatureData P202.CompletenessData P202.PolarComparisonData
open Geo0701.WeakLaplacianSpec

universe u

/-- Both Busemann functions of the given minimizing unit line have
nonpositive distributional Laplacian on the whole manifold. -/
def busemann_superharmonicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    2 ≤ n → LengthMetricComplete g →
    ∀ {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
      {R : CurvatureTensor S}, RepresentsCurvature C R → RicciLowerBound g R 0 →
    ∀ {q : ℝ → Phase S}, GeodesicLines.isUnitLineValue g C hC q →
    ∀ forward : Bool, weakLaplacianLE g ⊤ (LineLimits.busemannValue g q forward) 0

end Specs.Geo0701.LineSuperharmonic
