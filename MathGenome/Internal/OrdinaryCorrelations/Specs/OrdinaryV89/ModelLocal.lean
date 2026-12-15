import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SimultaneousModel

namespace OrdinaryV89.ModelLocalSpec

/-- The local correlations of the remainder for the pair selected at (X)
vanish after division by (XH), uniformly in the input and the choice. -/
def localCorrelationsStatement.{u,v} : Prop :=
  LocalUniformity.SimultaneousModelSpec.localCorrelationsStatement.{u,v}

end OrdinaryV89.ModelLocalSpec
