import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Power

namespace OrdinaryV89.CenteredTransferSpec

/-- The normalized complete remainder, with its model chosen at the original
scale, has vanishing normalized local uniformity at every fixed divisor scale. -/
def centeredTransferStatement.{u,v} : Prop :=
  LocalUniformity.PowerSpec.centeredTransferStatement.{u,v}

end OrdinaryV89.CenteredTransferSpec
