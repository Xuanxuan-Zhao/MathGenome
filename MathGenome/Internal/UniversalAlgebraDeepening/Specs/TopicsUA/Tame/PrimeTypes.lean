import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TraceQuotient
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalClassification

/-! The trace-invariance clause of TC10. Indices zero through four represent types 1 through 5. -/

universe s u

namespace TopicsUA.Tame.PrimeTypesSpec

open UniversalAlgebra MinimalImagesSpec TracesSpec TraceQuotientSpec PolynomialTypesSpec

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

def traceQuotientHasType (α : Congruence M) (N : Set A) (i : Fin 5) : Prop :=
  let Q := traceQuotientAlgebraValue α N
  ![polynomialType1Value Q, polynomialType2Value Q, polynomialType3Value Q,
    polynomialType4Value Q, polynomialType5Value Q] i

def HasPrimeTypeType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, Congruence M → Congruence M → Fin 5 → Prop

def hasPrimeTypeValue (α β : Congruence M) (i : Fin 5) : Prop :=
  ∃ U N : Set A,
    isMinimalSetValue α β U ∧ isTraceValue α β U N ∧ traceQuotientHasType α N i

def PrimeIntervalTypeType :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M}, isPrimeIntervalValue α β → Fin 5

noncomputable def primeIntervalTypeValue
    {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} (_h : isPrimeIntervalValue α β) : Fin 5 :=
  Classical.epsilon (hasPrimeTypeValue α β)

def ExistsUniquePrimeTypeType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M}, isPrimeIntervalValue α β → ∃! i, hasPrimeTypeValue α β i

def HasPrimeTypeIffTraceType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U N : Set A} {i : Fin 5},
    isPrimeIntervalValue α β → isMinimalSetValue α β U → isTraceValue α β U N →
    (hasPrimeTypeValue α β i ↔ traceQuotientHasType α N i)

def PrimeIntervalTypeEqIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} (h : isPrimeIntervalValue α β) (i : Fin 5),
    primeIntervalTypeValue h = i ↔ hasPrimeTypeValue α β i

end TopicsUA.Tame.PrimeTypesSpec
