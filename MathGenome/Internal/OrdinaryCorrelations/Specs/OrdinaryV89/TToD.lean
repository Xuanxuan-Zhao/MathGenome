import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

namespace OrdinaryV89.TToDSpec

/-- Uniform twisted cancellation gives divergence of the minimum squared prime
distance at every fixed polynomial height. -/
def tToDAtHeightStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b → T b →
    ∀ A : ℝ, 1 ≤ A → DAtHeight A b

end OrdinaryV89.TToDSpec
