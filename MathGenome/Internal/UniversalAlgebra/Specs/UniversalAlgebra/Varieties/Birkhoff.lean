import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.IdentityModelOperators
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe s u

namespace UniversalAlgebra.BirkhoffSpec

open IdentityModelOperatorsSpec (idValue modValue)
open VarietyOperatorSpec (hspValue varietyValue)
open IdentitySemanticsSpec (contextualIdentityValue)

def ModelsAreVarietyType : Prop :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)),
    varietyValue (modValue.{s, u} E)

/-- The signature, carriers, and product index sets fit in one common universe. -/
def ModIdEqHSPType : Prop :=
  ∀ {S : Signature.{u}} (K : Set (NonemptyAlg.{u, u} S)),
    modValue (idValue K) = hspValue K

def IsVarietyIffExistsModType : Prop :=
  ∀ {S : Signature.{u}} (K : Set (NonemptyAlg.{u, u} S)),
    varietyValue K ↔ ∃ E : Set (contextualIdentityValue S), modValue E = K

def MemModIdEmptyIffSubsingletonType : Prop :=
  ∀ {S : Signature.{s}} (A : NonemptyAlg.{s, u} S),
    A ∈ modValue (idValue (∅ : Set (NonemptyAlg.{s, u} S))) ↔ Subsingleton A.val.Carrier

def MemHSPEmptyIffSubsingletonType : Prop :=
  ∀ {S : Signature.{s}} (A : NonemptyAlg.{s, u} S),
    hspValue (∅ : Set (NonemptyAlg.{s, u} S)) A ↔ Subsingleton A.val.Carrier

end UniversalAlgebra.BirkhoffSpec

namespace UniversalAlgebra.SetBirkhoffSpec

universe w

open SetIdentityModelOperatorsSpec (idValue modValue)
open SetVarietyOperatorSpec (hspValue varietyValue)
open IdentitySemanticsSpec (contextualIdentityValue)

def ModelsAreVarietyType : Prop :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)),
    varietyValue (modValue.{s, w} E)

def ModIdEqHSPType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    modValue (idValue K) = hspValue K

def IsVarietyIffExistsModType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    varietyValue K ↔ ∃ E : Set (contextualIdentityValue S), modValue E = K

def MemModIdEmptyIffSubsingletonType : Prop :=
  ∀ {S : Signature.{s}} (A : SetAlg.{s, w} S),
    modValue (idValue (fun _ : SetAlg.{s, w} S => False)) A ↔ Subsingleton A.Carrier

def MemHSPEmptyIffSubsingletonType : Prop :=
  ∀ {S : Signature.{s}} (A : SetAlg.{s, w} S),
    hspValue (fun _ : SetAlg.{s, w} S => False) A ↔ Subsingleton A.Carrier

end UniversalAlgebra.SetBirkhoffSpec
