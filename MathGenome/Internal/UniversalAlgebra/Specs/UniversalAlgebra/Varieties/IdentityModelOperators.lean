import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras

universe s x u

namespace UniversalAlgebra.IdentityModelOperatorsSpec

open IdentitySemanticsSpec (contextualIdentityValue)

def ClassSatisfiesIdentityType :=
  ∀ {S : Signature.{s}} {X : Type x}, Set (NonemptyAlg.{s, u} S) → Term S X → Term S X → Prop

def classSatisfiesIdentityValue : ClassSatisfiesIdentityType.{s, x, u} :=
  fun K p q => ∀ A ∈ K, ∀ v,
    TermSyntaxSpec.evalValue A.val.algebra v p = TermSyntaxSpec.evalValue A.val.algebra v q

def IdType :=
  ∀ {S : Signature.{s}}, Set (NonemptyAlg.{s, u} S) → Set (contextualIdentityValue S)

def idValue : IdType.{s, u} :=
  fun K => {e | ∀ A ∈ K, ∀ v : Fin e.1 → A.val.Carrier,
    TermSyntaxSpec.evalValue A.val.algebra v e.2.1 = TermSyntaxSpec.evalValue A.val.algebra v e.2.2}

def ModType :=
  ∀ {S : Signature.{s}}, Set (contextualIdentityValue S) → Set (NonemptyAlg.{s, u} S)

def modValue : ModType.{s, u} :=
  fun E => {A | ∀ e ∈ E, ∀ v : Fin e.1 → A.val.Carrier,
    TermSyntaxSpec.evalValue A.val.algebra v e.2.1 = TermSyntaxSpec.evalValue A.val.algebra v e.2.2}

end UniversalAlgebra.IdentityModelOperatorsSpec

namespace UniversalAlgebra.SetIdentityModelOperatorsSpec

universe w

open IdentitySemanticsSpec (contextualIdentityValue satisfiesContextualIdentityValue
  satisfiesIdentityValue)

def ClassSatisfiesIdentityType :=
  ∀ {S : Signature.{s}} {X : Type x}, SetAlgClass.{s, w} S → Term S X → Term S X → Prop

def classSatisfiesIdentityValue : ClassSatisfiesIdentityType.{s, x, w} :=
  fun K p q => ∀ A, K A → satisfiesIdentityValue A.algebra p q

def IdType := ∀ {S : Signature.{s}}, SetAlgClass.{s, w} S → Set (contextualIdentityValue S)

def idValue : IdType.{s, w} :=
  fun K => {e | ∀ A, K A → satisfiesContextualIdentityValue A.algebra e}

def ModType := ∀ {S : Signature.{s}}, Set (contextualIdentityValue S) → SetAlgClass.{s, w} S

def modValue : ModType.{s, w} :=
  fun E A => ∀ e ∈ E, satisfiesContextualIdentityValue A.algebra e

end UniversalAlgebra.SetIdentityModelOperatorsSpec
