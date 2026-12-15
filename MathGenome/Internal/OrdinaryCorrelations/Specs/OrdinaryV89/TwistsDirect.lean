import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

namespace OrdinaryV89.TwistsDirectSpec

/-- Theorem 1.5: for one-bounded multiplicative sequences, strong
aperiodicity is equivalent to uniform cancellation of polynomial-height twists. -/
def twistsIffStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b → (D b ↔ T b)

/-- The prime-distance test is unchanged by any fixed polynomial height
with exponent at least one. -/
def heightIffStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b →
    ∀ A : ℝ, 1 ≤ A → (D b ↔ DAtHeight A b)

end OrdinaryV89.TwistsDirectSpec
