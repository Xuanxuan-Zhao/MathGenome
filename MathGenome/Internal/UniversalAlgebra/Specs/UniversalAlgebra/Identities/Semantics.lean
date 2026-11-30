import Mathlib.Basic.IsEmpty.Defs
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermSyntax

universe s x u

namespace UniversalAlgebra.IdentitySemanticsSpec

def ContextualIdentityType := Signature.{s} → Type s

def contextualIdentityValue : ContextualIdentityType.{s} :=
  fun S => Σ n : Nat, Term S (Fin n) × Term S (Fin n)

def SatisfiesIdentityType :=
  ∀ {S : Signature.{s}} {A : Type u} {X : Type x}, Algebra S A → Term S X → Term S X → Prop

def satisfiesIdentityValue : SatisfiesIdentityType.{s, u, x} :=
  fun M p q => ∀ v, TermSyntaxSpec.evalValue M v p = TermSyntaxSpec.evalValue M v q

def SatisfiesContextualIdentityType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → contextualIdentityValue S → Prop

def satisfiesContextualIdentityValue : SatisfiesContextualIdentityType.{s, u} :=
  fun M e => satisfiesIdentityValue M e.2.1 e.2.2

def SatisfiesIdentitiesType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Set (contextualIdentityValue S) → Prop

def satisfiesIdentitiesValue : SatisfiesIdentitiesType.{s, u} :=
  fun M E => ∀ e ∈ E, satisfiesContextualIdentityValue M e

def SatisfiesContextualIdentityZeroIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (p q : Term S (Fin 0)),
    satisfiesContextualIdentityValue M ⟨0, (p, q)⟩ ↔
      TermSyntaxSpec.evalValue M Fin.elim0 p = TermSyntaxSpec.evalValue M Fin.elim0 q

def SatisfiesContextualIdentityOfIsEmptyType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [IsEmpty A] (M : Algebra S A)
    (e : contextualIdentityValue S), 0 < e.1 → satisfiesContextualIdentityValue M e

end UniversalAlgebra.IdentitySemanticsSpec
