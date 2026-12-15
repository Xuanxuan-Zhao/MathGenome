import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs

namespace OrdinaryV89.MToTSpec
universe u

/-- Piecewise orthogonality implies uniform twisted prefix cancellation
at every fixed polynomial height, for any one-bounded sequence. -/
def mToTStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → M.{u} b → T b

end OrdinaryV89.MToTSpec
