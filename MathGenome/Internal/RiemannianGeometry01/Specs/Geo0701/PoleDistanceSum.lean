import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0501

set_option autoImplicit false

namespace Specs.Geo0701.PoleDistanceSum

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.CompletenessData P202.CompleteExponentialData P202.PolarComparisonData

universe u

/-- On a complete connected manifold with the positive Ricci lower bound,
a pair at the model diameter has constant sum of distances to its two points. -/
def distanceSumType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ k : ℝ, 0 < k → RicciLowerBound g R k →
    ∀ p q : M, lengthDistance g p q = (ModelFunctions.bValue k).toReal →
    ∀ x : M, lengthDistance g p x + lengthDistance g q x = (ModelFunctions.bValue k).toReal

end Specs.Geo0701.PoleDistanceSum
