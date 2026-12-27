import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SeparatedContacts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian

open MeasureTheory ProbabilityTheory Specs.JointAnalysis.AN08.John

namespace JointAnalysis.AN08.Specs

def johnGaussian : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {n : ℕ} [NeZero n] (p : Seminorm ℝ (Space n)),
    (∀ x, p x = 0 → x = 0) → IsJohnPosition {x | p x ≤ 1} →
    a₀ * Real.sqrt (Real.log ((n : ℝ) + 1)) ≤
      ∫ x, p x ∂stdGaussian (Space n)

end JointAnalysis.AN08.Specs
