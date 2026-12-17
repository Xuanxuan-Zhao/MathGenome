import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConditionalLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FixedProblem

namespace ArithmeticShiftLaws

/-- Assertion (P) of the paper, for a fixed finite tuple of completely
multiplicative phases sampled together at each cutoff. -/
def FixedPhaseProduct : FixedProblemSpec.fixedPhaseProductType :=
  ∀ (k : ℕ) (phases : Fin k → CoreSpec.CompletePhase) (default : Fin k → Circle)
    (N : ℕ → ℕ+) (law : ProcessLaw (Fin k → Circle)),
    IsJointShiftLimit default (fun _ i n => phases i n) N law →
      HasConditionalProduct.{0, 0} law

end ArithmeticShiftLaws
