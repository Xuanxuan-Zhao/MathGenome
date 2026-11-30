import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s u

namespace UniversalAlgebra.DaySufficiencySpec

/-- The Day identities in a single algebra imply the modular law for its congruences. -/
def CongruenceModularType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {n : ℕ} {m : Fin (n + 1) → Term S (Fin 4)},
    TermConditionsSpec.dayValue M m → TermConditionsSpec.algebraModularValue M

end UniversalAlgebra.DaySufficiencySpec
