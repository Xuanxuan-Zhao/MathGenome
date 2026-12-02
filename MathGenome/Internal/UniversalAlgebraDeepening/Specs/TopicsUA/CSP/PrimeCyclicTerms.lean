import Mathlib.Data.Nat.Prime.Defs
import Mathlib.SetTheory.Cardinal.Finite
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PinStructure

/-! The relational conclusions of CS15 on the singleton expansion. -/

namespace TopicsUA.CSP.PrimeCyclicTermsSpec

open OperationIdentitiesSpec

universe u v

/-- A Taylor polymorphism yields a cyclic polymorphism of every prime arity larger
than the domain, by applying the prime-arity assertion to the polymorphism algebra. -/
def existsCyclicPolymorphismOfPrimeArity : Prop :=
  ∀ {L : Signature.{u}} (C : Template.{u, v} L) {p : Nat},
    p.Prime → Nat.card C.Carrier < p →
    (∃ (n : Nat) (t : (Fin n → C.Carrier) → C.Carrier),
      Specs.isPolymorphism (PinStructureSpec.pinExpansion C) t ∧ taylor t) →
    ∃ c : (Fin p → C.Carrier) → C.Carrier,
      Specs.isPolymorphism (PinStructureSpec.pinExpansion C) c ∧ cyclic c

/-- The equivalences hold on the singleton expansion of each finite core,
and in fact of each finite nonempty template. -/
def polymorphismExistenceEquivalences : Prop :=
  ∀ {L : Signature.{u}} (C : Template.{u, v} L),
    let D := PinStructureSpec.pinExpansion C
    let T := ∃ (n : Nat) (t : (Fin n → C.Carrier) → C.Carrier),
      Specs.isPolymorphism D t ∧ taylor t
    let Cy := ∃ (n : Nat) (c : (Fin n → C.Carrier) → C.Carrier),
      Specs.isPolymorphism D c ∧ cyclic c
    let W := ∃ (n : Nat) (w : (Fin n → C.Carrier) → C.Carrier),
      Specs.isPolymorphism D w ∧ wnu w
    let S := ∃ s : (Fin 4 → C.Carrier) → C.Carrier,
      Specs.isPolymorphism D s ∧ siggers s
    (T ↔ Cy) ∧ (T ↔ W) ∧ (T ↔ S)

end TopicsUA.CSP.PrimeCyclicTermsSpec
