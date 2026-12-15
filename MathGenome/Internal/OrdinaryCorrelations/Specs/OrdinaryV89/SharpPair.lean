import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MultiplicativeInverse

namespace OrdinaryV89.SharpPairSpec

/-- The original model choice satisfies the joint conductor, full squared
distance and sharp height bounds under the fixed local bias. -/
def chosenPairBoundsStatement.{u, v} : Prop :=
  LocalUniformity.MultiplicativeInverseSpec.chosenPairBoundsStatement.{u, v}

end OrdinaryV89.SharpPairSpec
