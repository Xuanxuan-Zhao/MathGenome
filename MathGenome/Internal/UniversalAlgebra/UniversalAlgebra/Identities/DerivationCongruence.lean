import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.DerivationCongruence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Substitution

universe s x

namespace UniversalAlgebra.EquationalDerivation

variable {S : Signature.{s}} {X : Type x}

/-- The congruence on the absolute term algebra whose pairs are finitely derivable from `E`. -/
def congruence (E : Set (Term S X × Term S X)) : Congruence (Term.algebra S X) :=
  Congruence.ofSetoid
    { r := EquationalDerivation E
      iseqv := ⟨EquationalDerivation.refl, EquationalDerivation.symm,
        EquationalDerivation.trans⟩ }
    (fun σ _ _ h => EquationalDerivation.app σ h)

end UniversalAlgebra.EquationalDerivation
