import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ProjectionRealization
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PrimitivePositive

namespace TopicsUA.CSP.BooleanInterpretationSpec

universe u v w

/-- The Boolean template with the given relation tables, including tables of arity zero. -/
def booleanTemplate {M : Signature.{w}} (R : (s : M.Symbol) → Set (Fin (M.arity s) → Bool)) :
    Template.{w, 0} M where
  Carrier := Bool
  Rel := R
  fintypeCarrier := inferInstance
  nonemptyCarrier := inferInstance

/-- HD02. Every finite-signature Boolean template with nonempty basic relations
has a pp interpretation in a singleton expansion with no Taylor polymorphism. -/
def booleanInterpretation : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L)
    {M : Signature.{w}} (R : (s : M.Symbol) → Set (Fin (M.arity s) → Bool)),
    let A := PinStructureSpec.pinExpansion D
    (¬ ∃ (n : Nat) (f : (Fin n → A.Carrier) → A.Carrier),
      Specs.isPolymorphism A f ∧ OperationIdentitiesSpec.taylor f) →
    (∀ s, (R s).Nonempty) →
    Nonempty (Specs.ppInterpretation A (booleanTemplate R))

end TopicsUA.CSP.BooleanInterpretationSpec
