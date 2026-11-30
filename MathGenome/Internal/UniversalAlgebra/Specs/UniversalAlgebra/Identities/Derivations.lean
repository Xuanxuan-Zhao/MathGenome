import Mathlib.Basic.Finite.Defs
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.DerivationCongruence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.FullyInvariant

universe s x

namespace UniversalAlgebra
namespace DerivationsSpec

def CongruenceFullyInvariantType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (E : Set (Term S X × Term S X)),
    FullyInvariantSpec.fullyInvariantValue (congruenceValue E)

def IffFullyInvariantGeneratedType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (E : Set (Term S X × Term S X)) (p q : Term S X),
    EquationalDerivation E p q ↔ FullyInvariantSpec.generatedValue E p q

def FiniteSubsetType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {E : Set (Term S X × Term S X)} {p q : Term S X},
    EquationalDerivation E p q →
      ∃ F : Set (Term S X × Term S X), F.Finite ∧ F ⊆ E ∧ EquationalDerivation F p q

end DerivationsSpec
end UniversalAlgebra
