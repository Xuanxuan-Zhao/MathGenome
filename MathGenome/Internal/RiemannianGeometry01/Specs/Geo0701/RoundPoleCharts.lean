import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PolarIsometry
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FullPoleRays
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0402

set_option autoImplicit false

namespace Specs.Geo0701.RoundPoleCharts

open Set
open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
  P202.PolarComparisonData P202.PolarIntegrationData P202.SpaceFormData
open Specs.Geo0701.LocalScalar Specs.Geo0701.PolarIsometry

universe u

/-- The two maximal open balls have round polar isometries, including
their centers, and their radial Laplacians attain the comparison bounds
away from the poles. The two target centers are antipodal. -/
def round_pole_chartsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g →
    ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ F : CurveFamily (Phase S), IsMaximalFamily S C F →
    ∀ (p q : M) (k : ℝ), 0 < k → RicciLowerBound g R k →
    let a := (Real.sqrt k)⁻¹
    let b := Real.pi * a
    lengthDistance g p q = b →
    (∀ x : M, lengthDistance g p x + lengthDistance g q x = b) →
    metricBall g p b = ({q} : Set M)ᶜ ∧
    metricBall g q b = ({p} : Set M)ᶜ ∧
    (∀ x : M, x ≠ p → x ≠ q →
      laplacianValue g C (lengthDistance g p) x =
        ((n - 1 : ℕ) : ℝ) * ModelFunctions.comparisonCotangentValue k (lengthDistance g p x) ∧
      laplacianValue g C (lengthDistance g q) x =
        ((n - 1 : ℕ) : ℝ) * ModelFunctions.comparisonCotangentValue k (lengthDistance g q x)) ∧
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n a A),
      B.Conclusion ∧
      ∃ G : CurveFamily (Phase B.manifold), IsMaximalFamily B.manifold B.connection G ∧
        ∀ o : Sphere n a, ∃ o' : Sphere n a, o'.val = -o.val ∧
          metricBall B.metric o b = ({o'} : Set (Sphere n a))ᶜ ∧
          metricBall B.metric o' b = ({o} : Set (Sphere n a))ᶜ ∧
          BallIdentification g B.metric F G p o b ∧
          BallIdentification g B.metric F G q o' b

end Specs.Geo0701.RoundPoleCharts
