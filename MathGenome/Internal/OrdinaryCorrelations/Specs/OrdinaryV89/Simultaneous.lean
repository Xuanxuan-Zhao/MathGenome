import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SimultaneousModel

namespace OrdinaryV89.SimultaneousSpec

/-- The normalized local correlations vanish uniformly for every fixed test. -/
abbrev localCorrelationsStatement.{u,v} : Prop :=
  LocalUniformity.SimultaneousModelSpec.localCorrelationsStatement.{u,v}

/-- The scalar estimates, mean Gowers bound and long twisted-sum bound use the
same model as the local correlations conclusion. -/
abbrev simultaneousApproximationStatement : Prop :=
  LocalUniformity.SimultaneousModelSpec.simultaneousApproximationStatement

end OrdinaryV89.SimultaneousSpec
