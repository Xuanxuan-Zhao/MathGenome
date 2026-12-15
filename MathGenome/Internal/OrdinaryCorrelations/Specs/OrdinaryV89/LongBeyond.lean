import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dil

namespace OrdinaryV89.LongBeyondSpec

open Filter LocalUniformity LocalUniformity.ModelSpec

/-- The completely multiplicative extension has a long-twist saving whenever
the maximizing pair lies beyond the conductor or enlarged frequency box.
The exponent is common to every fixed choice of the three box parameters. -/
def longBeyondStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ A C D : ℝ, 1 ≤ A → 1 ≤ C → 1 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ¬ ZeroOnPositive f →
        IsMaximizer f X a →
        ((modelLog X ^ C < (a.xi.character.conductor : ℝ)) ∨
          X ^ A + 2 * modelLog X ^ (1 / 50 : ℝ) < |a.tau|) →
        DilSpec.LongTwistBound A C D κ K X (completeExtension f)

end OrdinaryV89.LongBeyondSpec
