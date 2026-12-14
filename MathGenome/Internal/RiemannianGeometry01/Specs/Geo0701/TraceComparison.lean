import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions

set_option autoImplicit false

open scoped BigOperators
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.JacobiMatrixData P202.RicciData
open Set

namespace Specs.Geo0701.TraceComparison

universe u

/-- The trace equation and its upper comparison along one segment of a unit
geodesic. The normal Jacobi operator is A'A⁻¹, and the Ricci bound is
required only on that segment. -/
def traceComparisonType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    2 ≤ n → ∀ (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C → ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
    IsGeodesicOn S C I.carrier q →
    ∀ (D : JacobiSystem S C R I q (n - 1)),
    ∀ (k t : ℝ), t ∈ ModelFunctions.comparisonIntervalValue k →
    Icc 0 t ⊆ I.carrier →
    (∀ r ∈ Icc 0 t, pairing g (q r).1 (q r).2 (q r).2 = 1) →
    (∀ r ∈ Icc 0 t,
      (∀ x y, pairing g (q r).1 (D.frame r x) (D.frame r y) = ∑ i, x i * y i) ∧
      (∀ w, (∃ x, D.frame r x = w) ↔ pairing g (q r).1 w (q r).2 = 0)) →
    (∀ r ∈ Ioc 0 t, Function.Bijective (D.A r)) →
    (∀ r ∈ Icc 0 t, ((n - 1 : ℕ) : ℝ) * k ≤ ricci R (q r).1 (q r).2 (q r).2) →
    (∀ r ∈ Ioc 0 t, HasDerivAt
      (fun a => LinearMap.trace ℝ (Euclidean (n - 1)) (riccati D a).toLinearMap)
      (-(LinearMap.trace ℝ (Euclidean (n - 1))
        (riccati D r * riccati D r).toLinearMap) - ricci R (q r).1 (q r).2 (q r).2) r) ∧
    LinearMap.trace ℝ (Euclidean (n - 1)) (riccati D t).toLinearMap ≤
      ((n - 1 : ℕ) : ℝ) * ModelFunctions.comparisonCotangentValue k t

end Specs.Geo0701.TraceComparison
