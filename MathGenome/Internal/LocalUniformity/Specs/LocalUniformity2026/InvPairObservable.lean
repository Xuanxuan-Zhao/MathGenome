import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPair

namespace LocalUniformity.InvPairObservableSpec

universe u v

/-- The full geometry of the differenced pair and its descended observable. -/
def observableStatement : Prop :=
  InvPairSpec.geometryStatement.{u,v}

end LocalUniformity.InvPairObservableSpec
