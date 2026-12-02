import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Polymorphisms
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PrimitivePositive

namespace TopicsUA.CSP.Specs

universe u v

set_option linter.checkUnivs false

/-- Every primitive-positive definable relation is invariant under each polymorphism. -/
def PPDefinablePreserves : Prop :=
  ∀ {L : Signature.{u}} {D : Template.{u, v} L} {r n : Nat}
    {R : Set (Fin r → D.Carrier)} {f : (Fin n → D.Carrier) → D.Carrier},
    ppDefinable D R → isPolymorphism D f → preserves f R

/-- On a finite template, a nonempty invariant relation has a primitive-positive definition. -/
def PPDefinableOfNonemptyOfPreserves : Prop :=
  ∀ {L : Signature.{u}} {D : Template.{u, v} L} {r : Nat} {R : Set (Fin r → D.Carrier)},
    R.Nonempty →
    (∀ {n : Nat} (f : (Fin n → D.Carrier) → D.Carrier), isPolymorphism D f → preserves f R) →
    ppDefinable D R

/-- All positive-arity operations preserve the empty relation. -/
def PreservesEmpty : Prop :=
  ∀ {A : Type v} {r n : Nat}, 0 < n →
    ∀ f : (Fin n → A) → A, preserves f (∅ : Set (Fin r → A))

/-- The empty relation of any arity has a pp definition precisely when some pp sentence
is unsatisfiable in the template. -/
def PPDefinableEmptyIffExistsUnsatisfiable : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) (r : Nat),
    ppDefinable D (∅ : Set (Fin r → D.Carrier)) ↔
      ∃ φ : PPFormula L 0, ∀ t : Fin 0 → D.Carrier, ¬ ppFormulaSatisfies φ D t

end TopicsUA.CSP.Specs
