import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.OneToTwo
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SlowDiagonal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearCompact

namespace JointAnalysis.AN08.Summing

private theorem inclusion_not_compact {K : Type} [RCLike K]
    (T : lp (fun _ : ℕ => K) 1 →L[K] lp (fun _ : ℕ => K) 2)
    (hT : ∀ x j, T x j = x j) :
    ¬ IsCompact (closure (T '' Metric.closedBall 0 1)) := by
  intro hc
  let e : ℕ → lp (fun _ : ℕ => K) 1 := fun i => lp.single 1 i 1
  have hm (i : ℕ) : T (e i) ∈ closure (T '' Metric.closedBall 0 1) := by
    refine subset_closure ⟨e i, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, show ‖e i‖ = ‖(1 : K)‖ from
      lp.norm_single zero_lt_one i _, norm_one]
  have sep (i j : ℕ) (h : i ≠ j) : 1 ≤ dist (T (e i)) (T (e j)) := by
    rw [dist_eq_norm]
    refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num) _ i)
    change 1 ≤ ‖T (e i) i - T (e j) i‖
    rw [hT, hT]
    dsimp only [e]
    rw [lp.single_apply_self, lp.single_apply_ne _ _ _ h, sub_zero, norm_one]
  obtain ⟨_, _, φ, hφ, ht⟩ := hc.tendsto_subseq hm
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq 1 zero_lt_one
  exact (sep _ _ (hφ (Nat.lt_succ_self n)).ne).not_gt
    (hn n le_rfl (n + 1) (Nat.le_succ n))

theorem compactnessAndSummability : Spec.compactnessAndSummability := by
  intro K _
  constructor
  · obtain ⟨T, hT, hs⟩ := oneToTwo K
    have hn := inclusion_not_compact T hT
    exact ⟨T, hT, hs, fun hc => hn (hc.isCompact_closure_image_closedBall 1),
      fun h => hn (AN07.nuclearCompact (T := T) h _ Metric.isBounded_closedBall)⟩
  · obtain ⟨D, _, _, _, _, _, ha, hp⟩ := SlowDiagonal.exampleOperator K
    exact ⟨D, ha, fun p h => (hp p h).2⟩

end JointAnalysis.AN08.Summing
