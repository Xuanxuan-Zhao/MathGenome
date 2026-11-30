import Mathlib.Order.Monotone.Defs
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.HSPClosure
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.IdentityModelOperators

universe s w

namespace UniversalAlgebra.SetIdentityModelCorrespondenceSpec

open SetIdentityModelOperatorsSpec (idValue modValue)
open IdentitySemanticsSpec (contextualIdentityValue satisfiesContextualIdentityValue
  satisfiesIdentitiesValue)
open SetVarietyOperatorSpec (hspValue varietyValue)

def LeModIffSubsetIdType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S)
    (E : Set (contextualIdentityValue S)), K ≤ modValue E ↔ E ⊆ idValue K

def IdAntitoneType : Prop :=
  ∀ {S : Signature.{s}}, Antitone (idValue.{s, w} (S := S))

def ModAntitoneType : Prop :=
  ∀ {S : Signature.{s}}, Antitone (modValue.{s, w} (S := S))

def LeModIdType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S), K ≤ modValue (idValue K)

def ModIdMonotoneType : Prop :=
  ∀ {S : Signature.{s}}, Monotone (modValue.{s, w} (S := S) ∘ idValue.{s, w})

def ModIdIdempotentType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S),
    modValue.{s, w} (idValue (modValue.{s, w} (idValue K))) = modValue.{s, w} (idValue K)

def SubsetIdModType : Prop :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)), E ⊆ idValue (modValue.{s, w} E)

def IdModMonotoneType : Prop :=
  ∀ {S : Signature.{s}}, Monotone (idValue.{s, w} (S := S) ∘ modValue.{s, w})

def IdModIdempotentType : Prop :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)),
    idValue (modValue.{s, w} (idValue (modValue.{s, w} E))) = idValue (modValue.{s, w} E)

/-- The class closure is HSP and is least among all varieties containing the class. -/
def ModIdGeneratedVarietyType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    modValue (idValue K) = hspValue K ∧
      IsLeast {L : SetAlgClass.{s, w} S | K ≤ L ∧ varietyValue L} (modValue (idValue K))

def MemIdModIffType : Prop :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)) (e : contextualIdentityValue S),
    e ∈ idValue (modValue.{s, w} E) ↔
      ∀ A : SetAlg.{s, w} S, satisfiesIdentitiesValue A.algebra E →
        satisfiesContextualIdentityValue A.algebra e

end UniversalAlgebra.SetIdentityModelCorrespondenceSpec
