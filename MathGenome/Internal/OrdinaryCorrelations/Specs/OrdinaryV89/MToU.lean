import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs

namespace OrdinaryV89.MToUSpec

/-- Piecewise orthogonality implies ordinary local uniformity for every
one-bounded arithmetic sequence. -/
def statement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → M.{0} b → U b

end OrdinaryV89.MToUSpec
