import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fixed

namespace OrdinaryV89.CrudePairSpec

/-- Fixed local bias puts the pair selected at the original scale in a
fixed logarithmic conductor box and a fixed polynomial frequency box. -/
abbrev crudePairStatement.{u,v} : Prop :=
  LocalUniformity.FixedSpec.polynomialBoxStatement.{u,v}

end OrdinaryV89.CrudePairSpec
