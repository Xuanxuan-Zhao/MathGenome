import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C01_06

open Set Metric MeasureTheory D11.Ch03
open scoped ENNReal

namespace Specs.JointAnalysis.AN03.C05_01

def finite_ball_covering : Prop :=
  ∀ (d : ℕ) [NeZero d] {ι : Type*} (s : Finset ι)
    (c : ι → Point d) (r : ι → ℝ),
    ∃ t : Finset ι, t ⊆ s ∧
      (↑t : Set ι).PairwiseDisjoint (fun i => ball (c i) (r i)) ∧
      (⋃ i ∈ s, ball (c i) (r i)) ⊆ (⋃ j ∈ t, ball (c j) (3 * r j)) ∧
      (volume : Measure (Point d)).completion (show Set (Point d) from ⋃ i ∈ s, ball (c i) (r i)) ≤
        (3 : ℝ≥0∞) ^ d * ∑ j ∈ t, (volume : Measure (Point d)).completion (Metric.ball (α := Point d) (c j) (r j))

end Specs.JointAnalysis.AN03.C05_01
