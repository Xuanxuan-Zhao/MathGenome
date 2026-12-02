import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.LocalPolynomials
import Mathlib.Order.Defs.PartialOrder

/-! Independent specifications for TC02, separating polynomials and minimal images. -/

set_option linter.checkUnivs false

universe s u

namespace TopicsUA.Tame.MinimalImagesSpec

open UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

def IsPrimeIntervalType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, Congruence M → Congruence M → Prop

def isPrimeIntervalValue (α β : Congruence M) : Prop :=
  α < β ∧ ∀ ⦃γ : Congruence M⦄, α < γ → ¬ γ < β

def IsSeparatingPolynomialType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Congruence M → Congruence M → (A → A) → Prop

def isSeparatingPolynomialValue (α β : Congruence M) (p : A → A) : Prop :=
  IsUnaryPolynomial M p ∧ ∃ a b : A, β a b ∧ ¬ α (p a) (p b)

def SeparatingImagesType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Congruence M → Congruence M → Set (Set A)

def separatingImagesValue (α β : Congruence M) : Set (Set A) :=
  {U | ∃ p : A → A, isSeparatingPolynomialValue α β p ∧ Set.range p = U}

def IsMinimalSetType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Congruence M → Congruence M → Set A → Prop

def isMinimalSetValue (α β : Congruence M) (U : Set A) : Prop :=
  U ∈ separatingImagesValue α β ∧
    ∀ ⦃V : Set A⦄, V ∈ separatingImagesValue α β → V ⊆ U → U ⊆ V

def IdIsSeparatingPolynomialType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M},
    isPrimeIntervalValue α β → isSeparatingPolynomialValue α β id

def SeparatingImagesNonemptyType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M},
    isPrimeIntervalValue α β → (separatingImagesValue α β).Nonempty

def ExistsMinimalSetType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M} [Finite A],
    isPrimeIntervalValue α β → ∃ U : Set A, isMinimalSetValue α β U

def ExistsPairOfMemSeparatingImagesType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M} {U : Set A},
    U ∈ separatingImagesValue α β → ∃ a ∈ U, ∃ b ∈ U, β a b ∧ ¬ α a b

def IsMinimalSetExistsPairType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M} {U : Set A},
    isMinimalSetValue α β U → ∃ a ∈ U, ∃ b ∈ U, β a b ∧ ¬ α a b

end TopicsUA.Tame.MinimalImagesSpec
