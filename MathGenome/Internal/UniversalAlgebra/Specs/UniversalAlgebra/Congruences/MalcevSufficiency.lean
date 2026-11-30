import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s u

namespace UniversalAlgebra.MalcevSufficiencySpec

/-- If a ternary term satisfies the two Mal'cev identities in a nonempty algebra,
every pair of congruences of that algebra permutes. -/
def CongruencePermutableOfMalcevType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Nonempty A] {M : Algebra S A}
    {p : Term S (Fin 3)}, TermConditionsSpec.malcevValue p M →
      TermConditionsSpec.algebraPermutableValue M

end UniversalAlgebra.MalcevSufficiencySpec
