import Mathlib.Tactic.Linarith
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MaximalNets
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.NetGraph
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.NetLocalFinite

namespace Geo05

universe u

/-- The graph on a positive-radius separated set in a proper metric space
is locally finite. -/
theorem netGraph_finite_neighborSet {X : Type u} [MetricSpace X] [ProperSpace X]
    {r : ℝ} {V : Set X} (hr : 0 < r) (hV : IsSeparated r V) (v : V) :
    ((netGraph r V).neighborSet v).Finite := by
  have hcompact := isCompact_closedBall v.val (3 * r)
  obtain ⟨centers, hfinite, hcover⟩ :=
    Metric.totallyBounded_iff.mp hcompact.totallyBounded (r / 3) (by linarith)
  have hball (c : X) : ({w : V | w.val ∈ Metric.ball c (r / 3)} : Set V).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    apply Subtype.ext
    by_contra hne
    have hsep := hV x.property y.property hne
    have hx' : dist x.val c < r / 3 := Metric.mem_ball.mp hx
    have hy' : dist y.val c < r / 3 := Metric.mem_ball.mp hy
    have htriangle := dist_triangle x.val c y.val
    rw [dist_comm c y.val] at htriangle
    linarith
  have hfiniteUnion :
      (⋃ c ∈ centers, {w : V | w.val ∈ Metric.ball c (r / 3)}).Finite :=
    hfinite.biUnion fun c _ => hball c
  apply hfiniteUnion.subset
  intro w hw
  have hadj := (netGraph_adj.mp ((netGraph r V).mem_neighborSet v w |>.mp hw)).2
  have hwball : w.val ∈ Metric.closedBall v.val (3 * r) :=
    Metric.mem_closedBall.mpr ((dist_comm v.val w.val) ▸ hadj)
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hcover hwball)
  obtain ⟨hc', hwc⟩ := Set.mem_iUnion.mp hc
  exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc', hwc⟩⟩

end Geo05
