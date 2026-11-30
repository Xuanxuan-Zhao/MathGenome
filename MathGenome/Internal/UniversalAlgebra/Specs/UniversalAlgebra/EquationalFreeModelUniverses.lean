import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.ContextualTermQuotient
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra

universe s x f t

namespace UniversalAlgebra.EquationalFreeModelUniversesSpec

open ContextualTermQuotientSpec (Equation congruenceValue termsValue)
open IdentitySemanticsSpec (satisfiesIdentitiesValue)
open TermSyntaxSpec (evalValue)

set_option linter.checkUnivs false

def AlgebraType :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (X : Type x),
    Algebra S (termsValue S E X)

def algebraValue : AlgebraType.{s, x} := fun S E X =>
  QuotientAlgebraSpec.quotientAlgebraValue (congruenceValue S E X)

def MkType :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (X : Type x),
    Hom (AbsoluteTermAlgebraSpec.algebraValue S X) (algebraValue S E X)

def mkValue : MkType.{s, x} := fun S E X =>
  QuotientAlgebraSpec.quotientMapValue (congruenceValue S E X)

def GeneratorType :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (X : Type x), X → termsValue S E X

def generatorValue : GeneratorType.{s, x} := fun S E X i => mkValue S E X (.var i)

def SatisfiesType : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (X : Type x),
    satisfiesIdentitiesValue (algebraValue S E X) E

def NonemptyType : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (X : Type x),
    Nonempty (termsValue S E X) ↔ Nonempty (Term S X)

def ExtensionType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {X : Type x}
    {B : Type t} (N : Algebra S B), satisfiesIdentitiesValue N E →
    ∀ v : X → B, ∃! h : Hom (algebraValue S E X) N, ∀ i, h (generatorValue S E X i) = v i

def ExtensionApplyType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {X : Type x}
    {B : Type t} {N : Algebra S B} (v : X → B) (h : Hom (algebraValue S E X) N),
    (∀ i, h (generatorValue S E X i) = v i) → ∀ p, h (mkValue S E X p) = evalValue N v p

def SoundnessType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {X : Type x}
    {B : Type t} (N : Algebra S B), satisfiesIdentitiesValue N E →
    ∀ (v : X → B) {p q : Term S X}, congruenceValue S E X p q → evalValue N v p = evalValue N v q

def SemanticKernelType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {X : Type x},
    Nonempty (Term S X) → ∀ p q : Term S X,
    congruenceValue S E X p q ↔
      ∀ (B : Type (max s x t)) [Nonempty B] (N : Algebra S B),
        satisfiesIdentitiesValue N E → ∀ v : X → B, evalValue N v p = evalValue N v q

def IsFreeAtType :=
  ∀ {S : Signature.{s}} {X : Type x} {F : Type f},
    Set (Equation S) → Algebra S F → (X → F) → Prop

def isFreeAtValue : IsFreeAtType.{s, x, f} := fun {S X _F} E M ι =>
  ∀ (B : Type t) [Nonempty B] (N : Algebra S B), satisfiesIdentitiesValue N E →
    ∀ v : X → B, ∃! h : Hom M N, ∀ i, h (ι i) = v i

def IsNonemptyFreeType := IsFreeAtType.{s, x, f}

def isNonemptyFreeValue : IsNonemptyFreeType.{s, x, f} := fun {_S _X F} E M ι =>
  Nonempty F ∧ satisfiesIdentitiesValue M E ∧ isFreeAtValue.{s, x, f, max s x f} E M ι

def FreeAtAnyType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {X : Type x}
    {F : Type f} {M : Algebra S F} {ι : X → F},
    isNonemptyFreeValue E M ι → isFreeAtValue.{s, x, f, t} E M ι

def FreeAtLargerIffType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {X : Type x}
    {F : Type f} (M : Algebra S F) (ι : X → F),
    Nonempty F → satisfiesIdentitiesValue M E →
    (isNonemptyFreeValue E M ι ↔ isFreeAtValue.{s, x, f, max s x f t} E M ι)

end UniversalAlgebra.EquationalFreeModelUniversesSpec
