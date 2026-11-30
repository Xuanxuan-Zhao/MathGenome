import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.IntegerCongruences

universe s

namespace UniversalAlgebra.IndecomposableIntegersSpec

open IntegerCongruenceSpec SubdirectClassificationSpec

/-- The additive integer group witnesses strictness of the subdirect implication. -/
def IntegerDirectlyIndecomposableNotSubdirectlyIrreducible : Prop :=
  directlyIndecomposableValue integerGroupAlgebraValue.{s} ∧
    ¬subdirectlyIrreducibleValue integerGroupAlgebraValue.{s}

end UniversalAlgebra.IndecomposableIntegersSpec
