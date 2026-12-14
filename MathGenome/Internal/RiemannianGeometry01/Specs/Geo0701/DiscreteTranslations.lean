import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicLines
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

set_option autoImplicit false

namespace Specs.Geo0701.DiscreteTranslations

open SmoothManifolds.AtlasData P202.ConnectionData P202.MetricData
  P202.GeodesicData P202.LeviCivitaData P202.KillingHopfData P202Specs.Topology

universe u v

/-- The faithful discrete translation action on an invariant line in a connected cover.
A nontrivial subgroup preserving the line is infinite cyclic. -/
def deckLineTranslationsType : Prop :=
  ∀ {n : ℕ} {X : Type u} {B : Type v} [TopologicalSpace X] [TopologicalSpace B]
    [ConnectedSpace X] {S : SmoothManifold n .euclidean X}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (p : C(X, B)), Covering p →
    ∀ (H : Subgroup (DeckGroup p)) (q : ℝ → Phase S),
      GeodesicLines.isUnitLineValue g C hC q →
      (∀ A : H, IsRiemannianIsometry g g A.val.val) →
      (∀ A : H, A.val.val '' Set.range (GeodesicLines.linePositionValue q) =
        Set.range (GeodesicLines.linePositionValue q)) →
      ∃ τ : H →* Multiplicative ℝ,
        (∀ (A : H) (t : ℝ), A.val.val (GeodesicLines.linePositionValue q t) =
          GeodesicLines.linePositionValue q (t + (τ A).toAdd)) ∧
        Function.Injective τ ∧ DiscreteTopology τ.range ∧
        (Nontrivial H → Nonempty (H ≃* Multiplicative ℤ))

end Specs.Geo0701.DiscreteTranslations
