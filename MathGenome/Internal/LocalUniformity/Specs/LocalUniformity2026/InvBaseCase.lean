import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankData

namespace LocalUniformity.InvBaseCaseSpec

/-- The order-two instance of the quantitative inverse theorem (U.1).
The witnessing nilsequence may be taken on the standard circle. -/
def inverseU2Statement : Prop :=
  InvRankDataSpec.InverseAtOrder.{0, 0} 2

end LocalUniformity.InvBaseCaseSpec
