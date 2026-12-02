import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.PrimeTypes
import Mathlib.Data.Fin.VecNotation

/-! Independent specifications for the Mal'cev restriction of TC10. -/

universe s u

namespace TopicsUA.Tame.MalcevTypesSpec

open UniversalAlgebra LocalPolynomialsSpec MinimalImagesSpec TracesSpec TraceQuotientSpec

def SatisfiesMalcevIdentitiesType :=
  ∀ {A : Type u}, ((Fin 3 → A) → A) → Prop

def satisfiesMalcevIdentitiesValue {A : Type u} (m : (Fin 3 → A) → A) : Prop :=
  (∀ x y, m ![x, y, y] = x) ∧ (∀ x y, m ![y, y, x] = x)

def TraceQuotientMalcevPolynomialType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U N : Set A} {m : (Fin 3 → A) → A},
    isTraceValue α β U N → isPrimeIntervalValue α β → isMinimalSetValue α β U →
    isPolynomialValue M m → satisfiesMalcevIdentitiesValue m →
    ∃ (e : A → A) (g : (Fin 3 → traceQuotientValue α N) → traceQuotientValue α N),
      IsUnaryPolynomial M e ∧ Set.range e = U ∧ (∀ a ∈ U, e a = a) ∧
      isPolynomialValue (traceQuotientAlgebraValue α N) g ∧
      satisfiesMalcevIdentitiesValue g ∧
      ∃ f : (Fin 3 → N) → N, ∀ x : Fin 3 → N,
        (f x : A) = e (m (fun i => (x i : A))) ∧
        (traceCongruenceValue α N).quotientMap (f x) =
          g (fun i => (traceCongruenceValue α N).quotientMap (x i))

/-- Indices 1 and 2 of `Fin 5` denote types 2 and 3, respectively. -/
def PrimeIntervalTypeOfMalcevPolynomialType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {m : (Fin 3 → A) → A},
    isPolynomialValue M m → satisfiesMalcevIdentitiesValue m →
    ∀ {α β : Congruence M} (h : isPrimeIntervalValue α β),
      PrimeTypesSpec.primeIntervalTypeValue h = 1 ∨ PrimeTypesSpec.primeIntervalTypeValue h = 2

end TopicsUA.Tame.MalcevTypesSpec
