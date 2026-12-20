import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ClosedOrder
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.MovingEndpoints
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AuxMetric
import Mathlib.Topology.Sequences

set_option autoImplicit false

namespace Geo0702.Causal.ClosedOrder

open Specs.Geo0702.Causal.ClosedOrder
open Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.Relations (CausalReachable)
open Filter
open scoped Topology

universe u

theorem causalRelationClosed : CausalRelationClosed.{u} := by
  intro n M _ S X hX
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  apply IsSeqClosed.isClosed
  intro pairs pq hrelated hlimit
  have hp : Tendsto (fun i => (pairs i).1) atTop (𝓝 pq.1) :=
    (continuous_fst.tendsto pq).comp hlimit
  have hq : Tendsto (fun i => (pairs i).2) atTop (𝓝 pq.2) :=
    (continuous_snd.tendsto pq).comp hlimit
  have hconnectors (i : ℕ) : CausalReachable X (pairs i).1 (pairs i).2 :=
    hrelated i
  choose l r c hc using hconnectors
  obtain ⟨h⟩ := Geo0702.exists_riemannianMetric S
  obtain ⟨a, b, N, arcs, φ, limit, _, _, _, _, hlimitArc, hp', hq'⟩ :=
    MovingEndpoints.compactnessWithMovingEndpoints
      X hX h pq.1 pq.2 (fun i => (pairs i).1) (fun i => (pairs i).2)
      hp hq l r c hc
  exact ⟨0, 1, limit, hlimitArc.2.1, hp', hq'⟩

theorem causalFutureClosed : CausalFutureClosed.{u} := by
  intro n M _ S X hX p
  exact (causalRelationClosed X hX).preimage (Continuous.prodMk_right p)

theorem causalPastClosed : CausalPastClosed.{u} := by
  intro n M _ S X hX q
  exact (causalRelationClosed X hX).preimage (Continuous.prodMk_left q)

end Geo0702.Causal.ClosedOrder
