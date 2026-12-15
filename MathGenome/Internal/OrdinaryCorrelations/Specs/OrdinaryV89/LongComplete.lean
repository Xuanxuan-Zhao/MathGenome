import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Scalar

namespace OrdinaryV89.LongCompleteSpec

open Filter LocalUniformity LocalUniformity.ModelSpec LocalUniformity.ScalarSpec

/-- The primitive twists of the complete difference on the shorter rough window. -/
def roughDifferenceStatement : Prop := ScalarSpec.roughDifferenceStatement

/-- The long criterion for the complete difference, i.e. three times the
normalized remainder. The saving is independent of the three box parameters. -/
def longCompleteStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ A C D : ℝ, 1 ≤ A → 1 ≤ C → 1 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ¬ ZeroOnPositive f →
        IsMaximizer f X a →
        DilSpec.LongTwistBound A C D κ K X (completeRemainder f X a)

/-- A common saving for the complete difference and the beyond-box extension. -/
def longSumsStatement : Prop := ScalarSpec.longSumsStatement

/-- Eventually the normalized complete remainder is one-bounded and obeys the
exact dilation identities for all small primes, even on their multiples. -/
def remainderDilationStatement : Prop :=
  ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ¬ ZeroOnPositive f →
      IsMaximizer f X a →
      let r : ArithmeticSequence := fun n => completeRemainder f X a n / 3
      OneBounded r ∧ DilSpec.ExactPrimeDilations (modelCutoff X) r f

end OrdinaryV89.LongCompleteSpec
