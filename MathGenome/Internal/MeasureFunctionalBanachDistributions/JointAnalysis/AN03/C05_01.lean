import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C05_01
import MathGenome.Internal.RealAnalysis.D11.Ch13.FiniteBallCovering
import MathGenome.Internal.RealAnalysis.D11.Ch03.EuclideanRegularity

open Set Metric MeasureTheory D11.Ch03

namespace JointAnalysis.AN03.C05_01

theorem finite_ball_covering : Specs.JointAnalysis.AN03.C05_01.finite_ball_covering := by
  intro d hd ι s c r
  let p := s.filter (fun i => 0 < r i)
  have hp : p ⊆ s := Finset.filter_subset _ _
  have hu : (⋃ i ∈ s, ball (c i) (r i)) = ⋃ i ∈ p, ball (c i) (r i) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      have hr : 0 < r i := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hxi)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hr⟩, hxi⟩
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨i, hp hi, hxi⟩
  obtain ⟨t, ht, hdis, hcov, hbound⟩ :=
    D11.Ch13.FiniteBallCovering.finite_ball_covering d p c r
      (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨t, ht.trans hp, hdis, hu ▸ hcov, ?_⟩
  have hm (E : Set (Point d)) :
      Specs.D11.Ch03.LebesgueMeasures.lebesgue_value d E =
        (volume : Measure (Point d)).completion E :=
    EuclideanRegularity.lebesgue_eq_volume d E
  rw [← hu] at hbound
  simpa only [hm] using hbound

end JointAnalysis.AN03.C05_01
