import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PeriodicFlow

set_option autoImplicit false

namespace Specs.Geo0701.ShortestClosed

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CriticalityData
open _root_.Geo0701.Specs.ClosedGeodesics
open scoped ENNReal

universe u

/-- On a compact connected Riemannian manifold of positive dimension,
a finite infimum of closed geodesic lengths is realized by a smooth
unit-speed closed geodesic. -/
def existsShortestType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C → ell g C < ⊤ →
    ∃ (P : ℝ) (q : ℝ → Phase S),
      isUnitClosedGeodesic g C P q ∧
      SmoothCurveOn S (fun t => (q t).1) Set.univ ∧
      ENNReal.ofReal (closedGeodesicLength g P q) = ell g C ∧
      ∀ (Q : ℝ) (r : ℝ → Phase S), isClosedGeodesic C Q r →
        closedGeodesicLength g P q ≤ closedGeodesicLength g Q r

end Specs.Geo0701.ShortestClosed
