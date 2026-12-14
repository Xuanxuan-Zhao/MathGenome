import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortPolygons

set_option autoImplicit false

namespace Geo0701.MinimizingPolygon.Specs

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData
open _root_.Specs.Geo0701.ShortLoopHomotopy
open Geo0701.ShortPolygons.Specs
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic nontrivial length)

universe u

/-- A nontrivial free homotopy class has a positive-length short polygon
minimizing partition length against every continuous loop in that class. -/
def minimizeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) {δ : ℝ}
    (hδ : 0 < δ) (connector : C(ClosePairs g δ × unitInterval, M)),
    SmallNeighborhoods g C δ → IsShortConnector g C δ connector →
    ∀ α : Loop M, nontrivial α →
      ∃ (k : ℕ) (v : ShortTuples g δ k) (β : Loop M),
        IsPolygon g hδ connector v (fun t => β.2 t) ∧
        freelyHomotopic α β ∧ 0 < length g β ∧
        ∀ γ : Loop M, freelyHomotopic α γ → length g β ≤ length g γ

end Geo0701.MinimizingPolygon.Specs
