import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions

set_option autoImplicit false

open scoped ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CurvatureData P202.JacobiMatrixData P202.PolarVolumeData P202.RicciData

namespace Specs.Geo0701.ScalarShapeRigidity

universe u

/-- Equality in the trace comparison along a unit geodesic. The radius bound
allows the model endpoint, since all conclusions are on the open interval. -/
def eq_of_trace_eqType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), 2 ≤ n →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q → 0 ∈ I.carrier →
      (∀ t ∈ I.carrier, pairing g (q t).1 (q t).2 (q t).2 = 1) →
    ∀ (D : JacobiSystem S C R I q (n - 1)), IsOrthonormalNormalFrame g D →
    ∀ (k r : ℝ), 0 < r → ENNReal.ofReal r ≤ ModelFunctions.bValue k →
      Set.Ioo 0 r ⊆ I.carrier →
      (∀ t ∈ Set.Ioo 0 r, Function.Bijective (D.A t)) →
      (∀ t ∈ Set.Ioo 0 r, ((n - 1 : ℕ) : ℝ) * k ≤ ricci R (q t).1 (q t).2 (q t).2) →
      (∀ t ∈ Set.Ioo 0 r, LinearMap.trace ℝ (Euclidean (n - 1)) (riccati D t).toLinearMap =
        ((n - 1 : ℕ) : ℝ) * ModelFunctions.comparisonCotangentValue k t) →
      ∀ t ∈ Set.Ioo 0 r,
        riccati D t = ModelFunctions.comparisonCotangentValue k t • (1 : Operator (n - 1)) ∧
        ricci R (q t).1 (q t).2 (q t).2 = ((n - 1 : ℕ) : ℝ) * k

end Specs.Geo0701.ScalarShapeRigidity
