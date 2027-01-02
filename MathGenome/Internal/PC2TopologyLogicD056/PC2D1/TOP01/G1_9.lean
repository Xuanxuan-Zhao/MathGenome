import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_9
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

namespace PC2D1.TOP01.G1_9
open PC2D1.TOP01.Covers
universe u v

theorem metric_refinement {X : Type u} {ι : Type v} [MetricSpace X]
    (U : ι → Set X) (hU : OpenCover U) :
    ∃ V : X → Set X, OpenCover V ∧ LocallyFinite V ∧ Refines V U ∧
      Refines (fun x => closure (V x)) U := by
  choose i hi using hU.1
  choose r hr hsub using fun x =>
    Metric.nhds_basis_closedBall.mem_iff.mp ((hU.2 (i x)).mem_nhds (hi x))
  let B := fun x => Metric.ball x (r x)
  have hB : ⋃ x, B x = Set.univ :=
    Set.iUnion_eq_univ_iff.mpr fun x => ⟨x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨V, ho, hc, hf, hv⟩ := precise_refinement B (fun _ => Metric.isOpen_ball) hB
  have hcl (x : X) : closure (V x) ⊆ U (i x) :=
    (closure_mono (hv x)).trans (Metric.closure_ball_subset_closedBall.trans (hsub x))
  exact ⟨V, ⟨Set.iUnion_eq_univ_iff.mp hc, ho⟩, hf,
    fun x => ⟨i x, subset_closure.trans (hcl x)⟩, fun x => ⟨i x, hcl x⟩⟩

end PC2D1.TOP01.G1_9
