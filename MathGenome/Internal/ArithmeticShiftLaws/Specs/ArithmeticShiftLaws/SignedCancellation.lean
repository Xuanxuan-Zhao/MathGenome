import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCriteria

namespace ArithmeticShiftLaws.SignedCancellationSpec

/-- A single prescribed phase can have negligible signed tails for a fixed
multiplicative kernel whose clipped prime weights are nonsummable. -/
def signedCancellationStatement : Prop :=
  let f : CoreSpec.Phase := fun _ => 1
  ∃ J : ℕ → ℂ, CoreSpec.IsMultiplicative J ∧
    ¬ TailCriteriaSpec.PrimeTailCriterion J ∧
    CoreSpec.IsCompletelyMultiplicative f ∧
    ∀ N : ℕ → ℕ, CoreSpec.IsCutoffSequence N →
      TailCriteriaSpec.TailNegligible N J (fun _ n => (f n : ℂ))

end ArithmeticShiftLaws.SignedCancellationSpec
