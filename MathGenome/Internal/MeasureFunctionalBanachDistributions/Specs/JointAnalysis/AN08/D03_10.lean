import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.OneToTwo
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SlowDiagonal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearCompact

namespace JointAnalysis.AN08.Summing.Spec

/-- AN08-D03-10. The second witness is independent of the exponent. -/
def compactnessAndSummability : Prop :=
  ∀ (K : Type) [RCLike K],
    (∃ T : lp (fun _ : ℕ => K) 1 →L[K] lp (fun _ : ℕ => K) 2,
      (∀ x j, T x j = x j) ∧ AbsolutelySumming 1 T ∧
      ¬ IsCompactOperator T ∧ ¬ _root_.Specs.JointAnalysis.AN07.IsNuclearMap T) ∧
    ∃ D : SlowDiagonal.H K →L[K] SlowDiagonal.H K,
      D ∈ Specs.approximable K (SlowDiagonal.H K) (SlowDiagonal.H K) ∧
      ∀ p : ℝ, 1 ≤ p → ¬ AbsolutelySumming p D

end JointAnalysis.AN08.Summing.Spec
