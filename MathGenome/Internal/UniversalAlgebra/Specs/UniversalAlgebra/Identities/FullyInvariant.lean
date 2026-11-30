import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeKernel
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Substitution

universe s x u w

namespace UniversalAlgebra.FullyInvariantSpec

open AbsoluteTermAlgebraSpec (algebraValue)

variable {S : Signature.{s}} {X : Type x}

def EndomorphismEqSubstHomType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (f : Hom (algebraValue S X) (algebraValue S X)),
    f = SubstitutionSpec.substHomValue (fun a => f (Term.var a))

def FullyInvariantType :=
  ∀ {S : Signature.{s}} {X : Type x}, Congruence (algebraValue S X) → Prop

def fullyInvariantValue (θ : Congruence (algebraValue S X)) : Prop :=
  ∀ (f : Hom (algebraValue S X) (algebraValue S X)) ⦃p q⦄,
    θ p q → θ (f p) (f q)

def GeneratedType :=
  ∀ {S : Signature.{s}} {X : Type x},
    Set (Term S X × Term S X) → Congruence (algebraValue S X)

def generatedValue (E : Set (Term S X × Term S X)) : Congruence (algebraValue S X) :=
  GeneratedCongruencesSpec.intersectionValue
    {θ | fullyInvariantValue θ ∧ ∀ ⦃p q⦄, (p, q) ∈ E → θ p q}

def GeneratedFullyInvariantType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (E : Set (Term S X × Term S X)),
    fullyInvariantValue (generatedValue E)

def GeneratedOfMemType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (E : Set (Term S X × Term S X))
    ⦃p q : Term S X⦄, (p, q) ∈ E → generatedValue E p q

def GeneratedLeType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (E : Set (Term S X × Term S X))
    (θ : Congruence (algebraValue S X)), fullyInvariantValue θ →
    (∀ ⦃p q⦄, (p, q) ∈ E → θ p q) → generatedValue E ≤ θ

def RelativeIdentityCongruenceFullyInvariantType : Prop :=
  ∀ {S : Signature.{u}} (K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    fullyInvariantValue (RelativeFreeKernelSpec.identityCongruenceValue K X)

def SetRelativeIdentityCongruenceFullyInvariantType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (X : Type x),
    fullyInvariantValue (SetRelativeFreeSpec.identityCongruence K X)

end UniversalAlgebra.FullyInvariantSpec
