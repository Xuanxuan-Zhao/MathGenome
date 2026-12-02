import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.PrimeTypes
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TaylorIdentity

/-! Independent specifications for the type set and Taylor term existence in DA02. -/

universe s w

namespace TopicsUA.Tame.VarietyTypesSpec

open UniversalAlgebra

def VarietyTypeSetType :=
  ∀ {S : Signature.{s}}, SetAlgClass.{s, w} S → Set (Fin 5)

def varietyTypeSetValue {S : Signature.{s}} (V : SetAlgClass.{s, w} S) : Set (Fin 5) :=
  {i | ∃ (B : SetAlg.{s, w} S) (_ : V B) (hfin : Finite B.Carrier)
      (α β : Congruence B.algebra) (h : MinimalImagesSpec.isPrimeIntervalValue α β),
    letI : Finite B.Carrier := hfin
    letI : Nonempty B.Carrier := B.nonempty
    PrimeTypesSpec.primeIntervalTypeValue h = i}

def VarietyPredicateType :=
  ∀ {S : Signature.{s}}, SetAlgClass.{s, w} S → Prop

def omitsTypeOneValue {S : Signature.{s}} (V : SetAlgClass.{s, w} S) : Prop :=
  (0 : Fin 5) ∉ varietyTypeSetValue V

def hasTaylorTermValue {S : Signature.{s}} (V : SetAlgClass.{s, w} S) : Prop :=
  ∃ (n : Nat) (t : Term S (Fin n)), TaylorIdentitySpec.taylorTermIn V t

def MemVarietyTypeSetIffType : Prop :=
  ∀ {S : Signature.{s}} (V : SetAlgClass.{s, w} S) (i : Fin 5),
    i ∈ varietyTypeSetValue V ↔
      ∃ B : SetAlg.{s, w} S, V B ∧ Finite B.Carrier ∧
        ∃ α β : Congruence B.algebra, MinimalImagesSpec.isPrimeIntervalValue α β ∧
          PrimeTypesSpec.hasPrimeTypeValue α β i

end TopicsUA.Tame.VarietyTypesSpec
