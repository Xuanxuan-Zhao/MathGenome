import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalImages

/-! Independent specifications for TC03, transport between minimal sets. -/

set_option linter.checkUnivs false

universe s u

namespace TopicsUA.Tame.MinimalTransportSpec

open UniversalAlgebra LocalPolynomialsSpec MinimalImagesSpec

variable {S : Signature.{s}} {A : Type u}

def AreInversePolynomialRestrictionsType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → {U V : Set A} →
    (U ≃ V) → (A → A) → (A → A) → Prop

/-- The specified ambient polynomials induce the two directions of the bijection. -/
def areInversePolynomialRestrictionsValue (M : Algebra S A) {U V : Set A}
    (e : U ≃ V) (f r : A → A) : Prop :=
  IsUnaryPolynomial M f ∧ IsUnaryPolynomial M r ∧
    (∀ x : U, (e x : A) = f x) ∧
    (∀ y : V, (e.symm y : A) = r y)

def PreservesCongruencesType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U V : Set A}
    {e : U ≃ V} {f r : A → A},
    areInversePolynomialRestrictionsValue M e f r →
    ∀ (θ : Congruence M) (a b : U), θ (e a : A) (e b : A) ↔ θ (a : A) (b : A)

def PolynomiallyEquivalentType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U V : Set A}
    {e : U ≃ V} {f r : A → A},
    areInversePolynomialRestrictionsValue M e f r →
    polynomiallyEquivalentValue (inducedAlgebraValue M U) (inducedAlgebraValue M V) e

def ExistsPolynomialInverseType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U : Set A},
    isPrimeIntervalValue α β → isMinimalSetValue α β U →
    ∀ {f : A → A}, IsUnaryPolynomial M f →
      ∀ {a b : A}, a ∈ U → b ∈ U → β a b → ¬ α (f a) (f b) →
        isMinimalSetValue α β (f '' U) ∧
          ∃ (e : U ≃ (f '' U : Set A)) (r : A → A),
            areInversePolynomialRestrictionsValue M e f r

def ExistsPolynomialTransportType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U V : Set A},
    isPrimeIntervalValue α β → isMinimalSetValue α β U → isMinimalSetValue α β V →
      ∃ (e : U ≃ V) (f r : A → A), areInversePolynomialRestrictionsValue M e f r

def MinimalSetTheoremType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U : Set A},
    isPrimeIntervalValue α β → isMinimalSetValue α β U →
      (∃ e : A → A, IsUnaryPolynomial M e ∧ Set.range e = U ∧
        (∀ x, e (e x) = e x) ∧ ∀ x ∈ U, e x = x) ∧
      (∀ {a b : A}, β a b → ¬ α a b →
        ∃ p : A → A, IsUnaryPolynomial M p ∧ Set.range p = U ∧ ¬ α (p a) (p b)) ∧
      (∀ {f : A → A}, IsUnaryPolynomial M f →
        ∀ {a b : A}, a ∈ U → b ∈ U → β a b → ¬ α (f a) (f b) →
          isMinimalSetValue α β (f '' U) ∧
            ∃ (e : U ≃ (f '' U : Set A)) (r : A → A),
              areInversePolynomialRestrictionsValue M e f r) ∧
      (∀ {V : Set A}, isMinimalSetValue α β V →
        ∃ (e : U ≃ V) (f r : A → A), areInversePolynomialRestrictionsValue M e f r)

end TopicsUA.Tame.MinimalTransportSpec
