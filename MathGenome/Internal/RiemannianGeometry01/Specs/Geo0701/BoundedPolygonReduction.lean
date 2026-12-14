import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortPolygons

set_option autoImplicit false

namespace Geo0701.BoundedPolygonReduction.Specs

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData
open _root_.Specs.Geo0701.ShortLoopHomotopy
open Geo0701.ShortPolygons.Specs
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic length)
open scoped ENNReal

universe u

/-- A single number of polygon edges suffices for all loops with the given
finite length bound. The cyclic tuple has `k + 1` vertices. -/
def reduceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) {δ : ℝ}
    (hδ : 0 < δ) (connector : C(ClosePairs g δ × unitInterval, M)),
    SmallNeighborhoods g C δ → IsShortConnector g C δ connector →
    ∀ B : ℝ, 0 < B →
      ∃ k : ℕ, ∀ α : Loop M, length g α ≤ ENNReal.ofReal B →
        ∃ (v : ShortTuples g δ k) (β : Loop M),
          IsPolygon g hδ connector v (fun t => β.2 t) ∧
          freelyHomotopic α β ∧ length g β ≤ length g α

end Geo0701.BoundedPolygonReduction.Specs
