import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

open Filter

namespace OrdinaryV89.CompleteTwistsSpec

/-- The quantitative bound for the normalized twisted mean in Section 27.3.
The threshold for the real cutoff may depend on the fixed parameters. -/
def meanBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (b : ArithmeticSequence), OneBounded b → CompletelyMultiplicative b → D b →
      ∀ (A : ℝ), 1 ≤ A → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        ∀ K : ℝ, 1 < K →
          ∀ᶠ X in atTop, ∀ v : ℝ, |v| ≤ X ^ A →
            ‖twistedPrefixAverage b χ v X‖ ≤ C *
              (Real.exp (-Real.exp (-K) * minimumDistanceSq b χ (A + 1) X) +
                K⁻¹ + Real.log (Real.log X) / Real.log X)

/-- Strong aperiodicity implies uniform cancellation of polynomial-height
twists for completely multiplicative functions. -/
def twistsStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → CompletelyMultiplicative b → D b → T b

end OrdinaryV89.CompleteTwistsSpec
