import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TransferCriterion

namespace OrdinaryV89.TransferSpec

/-- The transfer criterion for a fixed geometry and observable, with
exponents independent of the scales, remainder, and long-twist saving. -/
abbrev transferStatement.{u,v} : Prop :=
  LocalUniformity.TransferCriterionSpec.transferCriterionStatement.{u,v}

end OrdinaryV89.TransferSpec
