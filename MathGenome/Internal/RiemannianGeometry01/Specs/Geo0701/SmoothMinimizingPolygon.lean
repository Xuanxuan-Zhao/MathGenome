import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortPolygons
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedGeodesics

set_option autoImplicit false

namespace Geo0701.SmoothMinimizingPolygon.Specs

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompleteExponentialData
open Geo0701.ShortPolygons.Specs (ShortTuples cyclicIndex edgeTime IsPolygon)
open _root_.Specs.Geo0701.ShortLoopHomotopy
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic)
open Geo0701.Specs.ClosedGeodesics (isUnitClosedGeodesic closedGeodesicLength)
open Set unitInterval
open scoped ENNReal BigOperators

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
  {S : SmoothManifold n .euclidean M} {δ : ℝ} {k : ℕ}

/-- The length of an edge of the cyclic tuple. -/
noncomputable def edgeLength (g : RiemannianMetric S) (v : ShortTuples g δ k)
    (i : Fin (k + 1)) : ℝ :=
  lengthDistance g (v.val (cyclicIndex i.castSucc)) (v.val (cyclicIndex i.succ))

/-- The elapsed length along the original polygon at parameter `t`. A
constant edge contributes zero throughout its original time interval. -/
noncomputable def arclengthTime (g : RiemannianMetric S) (v : ShortTuples g δ k)
    (t : I) : ℝ :=
  ∑ i : Fin (k + 1), edgeLength g v i * (edgeTime i t : ℝ)

/-- A positive-length polygon minimizing in its free class has a periodic
unit-speed phase parametrization, with the same traversal starting at the
original initial vertex. It minimizes between sufficiently nearby times,
including around each period boundary. -/
def smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ {δ : ℝ} (hδ : 0 < δ) (connector : C(ClosePairs g δ × I, M)),
    SmallNeighborhoods g C δ → IsShortConnector g C δ connector →
    ∀ {k : ℕ} (v : ShortTuples g δ k) (α : Loop M),
    IsPolygon g hδ connector v (fun t => α.2 t) →
    (∀ β : Loop M, freelyHomotopic α β →
      Geo0701.FreeLoops.Specs.length g α ≤ Geo0701.FreeLoops.Specs.length g β) →
    let L := ∑ i : Fin (k + 1), edgeLength g v i
    0 < L →
    ∃ (q : ℝ → Phase S) (β : Loop M),
      isUnitClosedGeodesic g C L q ∧
      (∀ t : I, (q (arclengthTime g v t)).1 = α.2 t) ∧
      (∀ t : I, β.2 t = (q (L * (t : ℝ))).1) ∧
      freelyHomotopic α β ∧
      Geo0701.FreeLoops.Specs.length g β = Geo0701.FreeLoops.Specs.length g α ∧
      Geo0701.FreeLoops.Specs.length g β = ENNReal.ofReal L ∧
      closedGeodesicLength g L q = L ∧
      ∀ t : ℝ, ∃ ε > 0, ∀ s ∈ Ioo (t - ε) (t + ε), ∀ r ∈ Ioo (t - ε) (t + ε),
        s ≤ r → lengthDistance g (q s).1 (q r).1 = r - s

end Geo0701.SmoothMinimizingPolygon.Specs
