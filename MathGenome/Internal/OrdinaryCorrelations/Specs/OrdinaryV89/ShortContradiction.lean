import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

namespace OrdinaryV89.ShortContradictionSpec

/-- The implication (D) → (C) for a fixed one-bounded multiplicative function. -/
def primeImpliesLogarithmicStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b → D b → C b

end OrdinaryV89.ShortContradictionSpec
