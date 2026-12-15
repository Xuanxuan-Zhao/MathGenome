import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OriginalTwist

namespace OrdinaryV89.LocalInverseSpec

/-- Local inversion with a common primitive character and frequency for the
sharp bounds, the odd long sum, and the full sum for completely multiplicative inputs. -/
def originalTwistStatement.{u, v} : Prop :=
  LocalUniformity.OriginalTwistSpec.originalTwistStatement.{u, v}

end OrdinaryV89.LocalInverseSpec
