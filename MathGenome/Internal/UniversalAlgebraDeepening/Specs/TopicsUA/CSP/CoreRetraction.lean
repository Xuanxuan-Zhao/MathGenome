import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite

namespace TopicsUA.CSP.Specs

universe u v
-- The expected types are themselves universe-polymorphic data.
set_option linter.checkUnivs false

def EndomorphismType :=
  ∀ {L : Signature.{u}}, RelStructure.{u, v} L → Type v

def endomorphism : EndomorphismType.{u, v} :=
  fun A => hom A A

def IsAutomorphismType :=
  ∀ {L : Signature.{u}} (A : RelStructure.{u, v} L), (A.Carrier → A.Carrier) → Prop

def isAutomorphism : IsAutomorphismType.{u, v} :=
  fun A f => ∃ e : A.Carrier ≃ A.Carrier,
    (e : A.Carrier → A.Carrier) = f ∧ isHom A A e ∧ isHom A A e.symm

def IsCoreType :=
  ∀ {L : Signature.{u}}, Template.{u, v} L → Prop

def isCore : IsCoreType.{u, v} :=
  fun D => ∀ f : endomorphism D.toRelStructure, isAutomorphism D.toRelStructure f.val

def InducedTemplateType :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) (S : Set D.Carrier),
    S.Nonempty → Template.{u, v} L

/-- Induce the relations on the subtype, in the original signature. Pulling back
the tables along inclusion also preserves the truth value of every nullary relation. -/
noncomputable def inducedTemplate : InducedTemplateType.{u, v} :=
  fun D S hS => {
    Carrier := S
    Rel := fun s => {x | (fun j => (x j).val) ∈ D.Rel s}
    fintypeCarrier := Fintype.ofFinite S
    nonemptyCarrier := hS.to_subtype
  }

/-- The inclusion and retraction are homomorphisms in the original signature.
The common instance language uses the same variable count and constraint list. -/
def ExistsCoreRetractType : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L),
    ∃ f : endomorphism D.toRelStructure,
      (∀ g : endomorphism D.toRelStructure,
        Nat.card (Set.range f.val) ≤ Nat.card (Set.range g.val)) ∧
      let C := inducedTemplate D (Set.range f.val) (Set.range_nonempty f.val)
      isCore C ∧ isHom C.toRelStructure D.toRelStructure Subtype.val ∧
        ∃ r : hom D.toRelStructure C.toRelStructure,
          Function.LeftInverse r.val Subtype.val ∧
            ∀ I : Instance L, satisfiable I C ↔ satisfiable I D

end TopicsUA.CSP.Specs
