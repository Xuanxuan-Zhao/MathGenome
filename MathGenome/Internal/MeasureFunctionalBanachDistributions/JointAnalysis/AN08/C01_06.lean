import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C01_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C06_08

namespace JointAnalysis.AN08.C01_06
open Filter Topology ExpandedFA.P1.C01SequenceSpaces ExpandedFA.P1.Schur
universe u

theorem sphere : Spec.sphere.{u} := by
  intro K _ E
  obtain ⟨s, hs, ht⟩ := AN07.C06_08.nullNet K
  refine ⟨mem_closure_of_tendsto ht ?_, AN07.C06_08.noNullSequence K⟩
  exact Eventually.of_forall fun F => ⟨s F, hs F, rfl⟩

theorem partialSums : Spec.partialSums.{u} := by
  intro K _ s
  refine ⟨?_, c0PartialSums_weakCauchy, ?_⟩
  · intro n
    change ‖(c0PartialSums (𝕜 := K) n).val‖ ≤ 1
    apply lp.norm_le_of_forall_le zero_le_one
    intro j
    rw [c0PartialSums_apply]
    split <;> simp
  · rintro ⟨l, hl⟩
    have hvanish : Tendsto (fun j => l.val j) atTop (𝓝 0) := l.property
    obtain ⟨j, hj⟩ := (hvanish.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists
    have htest : Tendsto (fun n => c0Evaluation (𝕜 := K) j (s n)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop j] with n hn
      change 1 = (c0PartialSums (𝕜 := K) n).val j
      simp [hn]
    have he : l.val j = 1 := tendsto_nhds_unique (hl (c0Evaluation j)) htest
    change l.val j ∈ Metric.ball (0 : K) 1 at hj
    simp [Metric.mem_ball, he] at hj

end JointAnalysis.AN08.C01_06
