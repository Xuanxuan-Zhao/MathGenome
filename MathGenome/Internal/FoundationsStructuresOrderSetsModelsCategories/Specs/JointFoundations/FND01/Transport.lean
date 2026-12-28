import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Signatures
import Mathlib.Logic.Equiv.Defs

open UniversalAlgebra

universe s u v w

namespace JointFoundations.FND01

/-- A separate signature indexes predicates by symbol and arity. -/
abbrev Relations (R : Signature.{s}) (X : Type u) :=
  (r : R.Symbol) → (Fin (R.arity r) → X) → Prop

namespace TransportSpec

def OperationsType :=
  {S : Signature.{s}} → {X : Type u} → {Y : Type v} → (X ≃ Y) → Algebra S X → Algebra S Y

def operationsValue : OperationsType.{s,u,v} :=
  fun e A => ⟨fun f y => e (A.op f (e.symm ∘ y))⟩

def RelationsType :=
  {R : Signature.{s}} → {X : Type u} → {Y : Type v} → (X ≃ Y) → Relations R X → Relations R Y

def relationsValue : RelationsType.{s,u,v} :=
  fun e P r y => P r (e.symm ∘ y)

def operationsIff : Prop :=
  ∀ {S : Signature.{s}} {X : Type u} {Y : Type v} (e : X ≃ Y) (A : Algebra S X)
    (B : Algebra S Y), B = operationsValue e A ↔
    ∀ f x, e (A.op f x) = B.op f (e ∘ x)

def relationsIff : Prop :=
  ∀ {R : Signature.{s}} {X : Type u} {Y : Type v} (e : X ≃ Y) (P : Relations R X)
    (Q : Relations R Y), Q = relationsValue (R := R) e P ↔
    ∀ r x, P r x ↔ Q r (e ∘ x)

def operationsRefl : Prop :=
  ∀ {S : Signature.{s}} {X : Type u} (A : Algebra S X), operationsValue (Equiv.refl X) A = A

def relationsRefl : Prop :=
  ∀ {R : Signature.{s}} {X : Type u} (P : Relations R X),
    relationsValue (R := R) (Equiv.refl X) P = P

def operationsTrans : Prop :=
  ∀ {S : Signature.{s}} {X : Type u} {Y : Type v} {Z : Type w}
    (e : X ≃ Y) (d : Y ≃ Z) (A : Algebra S X),
    operationsValue (e.trans d) A = operationsValue d (operationsValue e A)

def relationsTrans : Prop :=
  ∀ {R : Signature.{s}} {X : Type u} {Y : Type v} {Z : Type w}
    (e : X ≃ Y) (d : Y ≃ Z) (P : Relations R X),
    relationsValue (R := R) (e.trans d) P =
      relationsValue (R := R) d (relationsValue (R := R) e P)

end TransportSpec
end JointFoundations.FND01
