import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fixed

namespace OrdinaryV89.FixedBiasSpec

/-- A fixed bias forces the scalar, distance and model-correlation bounds for
the pair selected at the original scale, uniformly in the input and the choice. -/
def modelBiasStatement.{u,v} : Prop :=
  LocalUniformity.FixedSpec.modelBiasStatement.{u,v}

end OrdinaryV89.FixedBiasSpec
