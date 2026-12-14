import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedGeodesics
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LoopLength

set_option autoImplicit false

namespace Geo0701.D0314.Specs

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic nontrivial normalize length)
open Geo0701.Specs.ClosedGeodesics (isUnitClosedGeodesic closedGeodesicLength)
open Set unitInterval
open scoped ENNReal

universe u

/-- D03.14. A nontrivial free homotopy class on a compact Riemannian
manifold contains a smooth unit-speed closed geodesic minimizing length
against every continuous representative of that class. -/
def exists_minimizing_closed_geodesicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}, 2 ≤ n →
    ∀ (g : RiemannianMetric S) (α : Loop M), nontrivial α →
    ∃ (C : Connection (tangentBundle S)) (L : ℝ) (q : ℝ → Phase S) (β : Loop M),
      IsLeviCivita g C ∧ isUnitClosedGeodesic g C L q ∧
      (∀ (t : ℝ) (e : ModelChart n .euclidean M), e ∈ S.smoothStructure.val →
        (q t).1 ∈ e.source → ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (e (q s).1).val) t) ∧
      (∀ t : I, β.2 t = (q (L * (t : ℝ))).1) ∧
      freelyHomotopic α β ∧
      closedGeodesicLength g L q = L ∧ length g β = ENNReal.ofReal L ∧
      (∀ γ : Loop M, freelyHomotopic α γ → ENNReal.ofReal L ≤ length g γ) ∧
      (∀ {a b : ℝ} (hab : a < b) (c : P202.CurveData.PiecewiseC1Curve S a b)
        (hc : c a = c b),
        let trace : C(Icc a b, M) :=
          ⟨fun t => c t, continuousOn_iff_continuous_domRestrict.mp c.continuousOn⟩
        freelyHomotopic α (normalize hab trace hc) → L ≤ P202.CurveData.length g c)

end Geo0701.D0314.Specs
