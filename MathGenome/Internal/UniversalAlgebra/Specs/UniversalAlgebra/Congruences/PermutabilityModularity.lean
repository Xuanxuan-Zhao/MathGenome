import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s u

namespace UniversalAlgebra.PermutabilityModularitySpec

/-- For a single nonempty algebra, pairwise permutability implies the modular law. -/
def PermutableImpliesModularType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Nonempty A] {M : Algebra S A},
    TermConditionsSpec.algebraPermutableValue M → TermConditionsSpec.algebraModularValue M

end UniversalAlgebra.PermutabilityModularitySpec
