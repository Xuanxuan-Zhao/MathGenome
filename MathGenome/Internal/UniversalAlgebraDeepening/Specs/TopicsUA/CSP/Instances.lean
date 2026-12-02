import Mathlib.Data.Fintype.Defs

/-!
# Finite fixed-template CSP interfaces

These data types are shared by the instance, homomorphism, and complexity statements.
-/

namespace TopicsUA.CSP

universe u v w

/-- A finite signature with a natural-number arity for each relation symbol. -/
structure Signature where
  Symbol : Type u
  arity : Symbol → Nat
  fintypeSymbol : Fintype Symbol

attribute [instance] Signature.fintypeSymbol

/-- A structure in a relational signature, with an arbitrary carrier. -/
structure RelStructure (L : Signature.{u}) where
  Carrier : Type v
  Rel (s : L.Symbol) : Set (Fin (L.arity s) → Carrier)

/-- A fixed template is a relational structure with a finite nonempty carrier. -/
structure Template (L : Signature.{u}) extends RelStructure.{u, v} L where
  fintypeCarrier : Fintype Carrier
  nonemptyCarrier : Nonempty Carrier

attribute [instance] Template.fintypeCarrier Template.nonemptyCarrier

/-- An occurrence of one relation symbol on an ordered scope. -/
abbrev Constraint (L : Signature.{u}) (n : Nat) :=
  Σ s : L.Symbol, Fin (L.arity s) → Fin n

/-- The variable count records every variable, including any absent from all scopes.
The constraint list retains repeated occurrences. -/
structure Instance (L : Signature.{u}) where
  numVars : Nat
  constraints : List (Constraint L numVars)

namespace Specs

-- The expected types are themselves universe-polymorphic data.
set_option linter.checkUnivs false

def AssignmentType :=
  ∀ {L : Signature.{u}}, Instance L → Template.{u, v} L → Type v

def assignment : AssignmentType.{u, v} :=
  fun I D => Fin I.numVars → D.Carrier

def SatisfiesType :=
  ∀ {L : Signature.{u}} (I : Instance L) (D : Template.{u, v} L), assignment I D → Prop

def satisfies : SatisfiesType.{u, v} :=
  fun I D a => ∀ c ∈ I.constraints, (fun j => a (c.2 j)) ∈ D.Rel c.1

def SatisfiableType :=
  ∀ {L : Signature.{u}}, Instance L → Template.{u, v} L → Prop

def satisfiable : SatisfiableType.{u, v} :=
  fun I D => ∃ a : assignment I D, satisfies I D a

def IsHomType :=
  ∀ {L : Signature.{u}} (A : RelStructure.{u, v} L) (B : RelStructure.{u, w} L),
    (A.Carrier → B.Carrier) → Prop

def isHom : IsHomType.{u, v, w} :=
  fun {L} A B f => ∀ s (x : Fin (L.arity s) → A.Carrier),
    x ∈ A.Rel s → (fun j => f (x j)) ∈ B.Rel s

def HomType :=
  ∀ {L : Signature.{u}}, RelStructure.{u, v} L → RelStructure.{u, w} L → Type (max v w)

def hom : HomType.{u, v, w} :=
  fun A B => {f : A.Carrier → B.Carrier // isHom A B f}

def PowerType :=
  ∀ {L : Signature.{u}}, RelStructure.{u, v} L → Nat → RelStructure.{u, v} L

def power : PowerType.{u, v} :=
  fun A n => {
    Carrier := Fin n → A.Carrier
    Rel := fun s => { x | ∀ i : Fin n, (fun j => x j i) ∈ A.Rel s }
  }

end Specs
end TopicsUA.CSP
