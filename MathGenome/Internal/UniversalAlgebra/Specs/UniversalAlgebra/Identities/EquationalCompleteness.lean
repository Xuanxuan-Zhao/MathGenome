import Mathlib.Basic.Finite.Defs
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.DerivationCongruence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.SemanticConsequence

universe s x u

namespace UniversalAlgebra.EquationalCompletenessSpec

open IdentitySemanticsSpec (satisfiesIdentityValue)

def SoundType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {E : Set (Term S X × Term S X)}
    {p q : Term S X} (_h : EquationalDerivation E p q) {A : Type u} (M : Algebra S A),
    (∀ ⦃a b : Term S X⦄, (a, b) ∈ E → satisfiesIdentityValue M a b) →
      satisfiesIdentityValue M p q

def IffDerivableType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} [Infinite X] (E : Set (Term S X × Term S X))
    (p q : Term S X), semanticConsequenceValue E p q ↔ EquationalDerivation E p q

def SatisfiesType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {E : Set (Term S X × Term S X)}
    {p q : Term S X} [Infinite X] (_h : semanticConsequenceValue E p q) {A : Type u}
    (M : Algebra S A),
    (∀ ⦃a b : Term S X⦄, (a, b) ∈ E → satisfiesIdentityValue M a b) →
      satisfiesIdentityValue M p q

def FiniteSubsetType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {E : Set (Term S X × Term S X)}
    {p q : Term S X} [Infinite X],
      semanticConsequenceValue E p q →
        ∃ F : Set (Term S X × Term S X), F.Finite ∧ F ⊆ E ∧ semanticConsequenceValue F p q

end UniversalAlgebra.EquationalCompletenessSpec
