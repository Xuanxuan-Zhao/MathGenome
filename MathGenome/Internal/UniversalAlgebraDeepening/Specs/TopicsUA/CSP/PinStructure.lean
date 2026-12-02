import Mathlib.Data.Fintype.Sum
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Polymorphisms
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TaylorIdentity

namespace TopicsUA.CSP.PinStructureSpec

open TopicsUA.Tame.TaylorIdentitySpec (idempotentOperation)

universe u v

set_option linter.checkUnivs false

def pinSignatureType :=
  ∀ {L : Signature.{u}}, Template.{u, v} L → Signature.{max u v}

def pinSignature : pinSignatureType.{u, v} :=
  fun {L} C => {
    Symbol := L.Symbol ⊕ C.Carrier
    arity := Sum.elim L.arity (fun _ => 1)
    fintypeSymbol := inferInstance
  }

def pinExpansionType :=
  ∀ {L : Signature.{u}} (C : Template.{u, v} L),
    Template.{max u v, v} (pinSignature C)

def pinExpansion : pinExpansionType.{u, v} :=
  fun C => {
    Carrier := C.Carrier
    Rel := fun s =>
      match s with
      | .inl r => C.Rel r
      | .inr c => {fun _ : Fin 1 => c}
    fintypeCarrier := C.fintypeCarrier
    nonemptyCarrier := C.nonemptyCarrier
  }

def pinExpansionRelInl : Prop :=
  ∀ {L : Signature.{u}} (C : Template.{u, v} L) (r : L.Symbol),
    (pinExpansion C).Rel (.inl r) = C.Rel r

def pinExpansionRelInr : Prop :=
  ∀ {L : Signature.{u}} (C : Template.{u, v} L) (c : C.Carrier),
    (pinExpansion C).Rel (.inr c) = {fun _ : Fin 1 => c}

def pinExpansionIsPolymorphismIff : Prop :=
  ∀ {L : Signature.{u}} (C : Template.{u, v} L) {n : Nat}
    (f : (Fin n → C.Carrier) → C.Carrier),
    Specs.isPolymorphism (pinExpansion C) f ↔
      Specs.isPolymorphism C f ∧ idempotentOperation f

def pinExpansionBasicOperationIdempotent : Prop :=
  ∀ {L : Signature.{u}} (C : Template.{u, v} L)
    (s : (Specs.polymorphismSignature (pinExpansion C)).Symbol),
    idempotentOperation ((Specs.polymorphismAlgebra (pinExpansion C)).op s)

end TopicsUA.CSP.PinStructureSpec
