import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.Residual
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.ShiftEntropy

open Filter

namespace ShiftLimits.ArithmeticBaseSpec

/-- Lemma 43.1. The residual satisfies both prime conditions, and every
ordinary shift limit of the background along the selected cutoffs has zero entropy. -/
def arithmeticBaseStatement : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+}, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ d : PowerDataSpec.PositivePowerData f N,
      Phase.RowConditions (fun j => (N (d.approximation.subsequence j) : ℕ))
        (PowerDataSpec.powerResidual d) ∧
      ∀ (ρ : ℕ → ℕ) (μ : ProcessSpec.ProcessLaw Circle), StrictMono ρ →
        ProcessSpec.IsShiftLimitAlong
          (fun j => (PowerDataSpec.powerBackground d (ρ j)).circleExtend)
          ((N ∘ d.approximation.subsequence) ∘ ρ) μ →
        EntropySpec.processEntropy μ = 0

end ShiftLimits.ArithmeticBaseSpec
