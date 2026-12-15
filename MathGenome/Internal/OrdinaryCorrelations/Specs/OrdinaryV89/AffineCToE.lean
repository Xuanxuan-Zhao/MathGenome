import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs

namespace OrdinaryV89.AffineCToESpec

/-- The implication from (C) to (E) in Theorem 1.1. Coprime multiplicativity
also allows the paper's identically zero case. -/
def cToEStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b →
    LocalUniformity.CoprimeMultiplicative b → C b → E b

end OrdinaryV89.AffineCToESpec
