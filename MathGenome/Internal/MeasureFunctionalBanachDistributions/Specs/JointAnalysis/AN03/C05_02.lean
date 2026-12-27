import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C01_06

open Set Metric D11.Ch03

namespace Specs.JointAnalysis.AN03.C05_02

def vitaliSelection : Prop :=
  ∀ (d : ℕ) [NeZero d] (E : Set (Point d)) (admissible : Point d → Set ℝ),
    (∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ r ∈ admissible x, 0 < r ∧ r ≤ ε) →
    ∃ (S : Set (Point d)) (r : Point d → ℝ),
      S.Countable ∧ S ⊆ E ∧
      (∀ x ∈ S, r x ∈ admissible x ∧ 0 < r x) ∧
      S.PairwiseDisjoint (fun x => closedBall x (r x)) ∧
      OuterVolume.outerVolume d (E \ ⋃ x ∈ S, closedBall x (r x)) = 0

end Specs.JointAnalysis.AN03.C05_02
