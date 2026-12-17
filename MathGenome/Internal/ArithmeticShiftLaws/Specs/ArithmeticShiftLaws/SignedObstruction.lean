import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCriteria

open Filter

namespace ArithmeticShiftLaws.SignedObstructionSpec

open CoreSpec TailCriteriaSpec

/-- A single phase witnesses failure of signed truncation at every divisor cutoff. -/
def signedObstructionStatement : Prop :=
  ∀ J : ℕ → ℂ, IsMultiplicative J → ¬ PrimeTailCriterion J →
    ∃ f : Phase, IsCompletelyMultiplicative f ∧
      (∀ p : ℕ, p.Prime →
        (f p : ℂ) = if J p = 0 then 1 else J p / (‖J p‖ : ℂ)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ,
        c ≤ liminf (fun N : ℕ => prefixEventProbability N
          {n | 1 < ‖truncationError J (fun m => (f m : ℂ)) D n‖}) atTop

end ArithmeticShiftLaws.SignedObstructionSpec
