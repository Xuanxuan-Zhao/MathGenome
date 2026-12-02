import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalImages
import Mathlib.Order.SetNotation

/-! Independent specifications for TC05, traces, body, and tail. -/

set_option linter.checkUnivs false

universe s u

namespace TopicsUA.Tame.TracesSpec

open UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

def IsTraceType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Congruence M → Congruence M → Set A → Set A → Prop

/-- An entire restricted β-class with two members in distinct restricted α-classes. -/
def isTraceValue (α β : Congruence M) (U N : Set A) : Prop :=
  (∃ a ∈ U, N = {x ∈ U | β a x}) ∧
    ∃ x ∈ N, ∃ y ∈ N, ¬ α x y

def TracesType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Congruence M → Congruence M → Set A → Set (Set A)

def tracesValue (α β : Congruence M) (U : Set A) : Set (Set A) :=
  {N | isTraceValue α β U N}

def BodyType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Congruence M → Congruence M → Set A → Set A

def bodyValue (α β : Congruence M) (U : Set A) : Set A :=
  ⋃₀ tracesValue α β U

def TailType := BodyType.{s, u}

def tailValue (α β : Congruence M) (U : Set A) : Set A :=
  U \ bodyValue α β U

def IsTraceEqClassType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M}
    {U N : Set A} {a : A},
    isTraceValue α β U N → a ∈ N → N = {x ∈ U | β a x}

def IsTraceExistsPairType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M}
    {U N : Set A},
    isTraceValue α β U N → ∃ a ∈ N, ∃ b ∈ N, β a b ∧ ¬ α a b

def IsTraceClassType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M}
    {U : Set A} {a b : A},
    a ∈ U → b ∈ U → β a b → ¬ α a b → isTraceValue α β U {x ∈ U | β a x}

def IsMinimalSetExistsTraceType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M}
    {U : Set A},
    MinimalImagesSpec.isMinimalSetValue α β U → ∃ N : Set A, isTraceValue α β U N

end TopicsUA.Tame.TracesSpec
