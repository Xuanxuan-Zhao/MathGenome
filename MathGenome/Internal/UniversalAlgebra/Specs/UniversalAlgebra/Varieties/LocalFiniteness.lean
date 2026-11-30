import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GroupModuleSignatures
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators
import Mathlib.Data.Set.Finite.Basic

universe s u i w

namespace UniversalAlgebra.LocalFinitenessSpec

open GeneratedSubuniverseSpec GroupModuleSignatureSpec VarietyOperatorSpec

def FinitelyGeneratedType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Prop

def finitelyGeneratedValue : FinitelyGeneratedType.{s, u} :=
  fun M => ∃ U : Set _, U.Finite ∧ generatedSubuniverseValue M U = Set.univ

def IsLocallyFiniteType :=
  ∀ {S : Signature.{s}}, classValue.{s, u} S → Prop

def isLocallyFiniteValue : IsLocallyFiniteType.{s, u} :=
  fun K => ∀ A, K A → finitelyGeneratedValue A.val.algebra → Finite A.val.Carrier

def GroupClassType := classValue.{s, u} groupSignatureValue.{s}

def groupClassValue : GroupClassType.{s, u} :=
  fun A => ∃ G : Group A.val.Carrier,
    A.val.algebra = @groupAlgebraValue.{u, s} A.val.Carrier G

def HSPIsLocallyFiniteType : Prop :=
  ∀ {S : Signature.{s}} {I : Type i} [Finite I] (K : I → NonemptyAlg.{s, u} S),
    (∀ j, Finite (K j).val.Carrier) → isLocallyFiniteValue (hspValue (Set.range K))

def GroupClassNotLocallyFiniteType : Prop :=
  ¬ isLocallyFiniteValue groupClassValue.{s, u}

def SetIsLocallyFiniteType :=
  ∀ {S : Signature.{s}}, SetAlgClass.{s, w} S → Prop

def setIsLocallyFiniteValue : SetIsLocallyFiniteType.{s, w} :=
  fun K => ∀ A, K A → finitelyGeneratedValue A.algebra → Finite A.Carrier

def SetHSPIsLocallyFiniteType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] {I : Type i} [Finite I]
    (K : I → SetAlg.{s, w} S),
    (∀ j, Finite (K j).Carrier) →
    setIsLocallyFiniteValue (SetVarietyOperatorSpec.hspValue (fun A => A ∈ Set.range K))

def SetGroupClassType := SetAlgClass.{s, w} groupSignatureValue.{s}

def setGroupClassValue : SetGroupClassType.{s, w} :=
  fun A => ∃ G : Group A.Carrier, A.algebra = @groupAlgebraValue.{w, s} A.Carrier G

def SetInfiniteCyclicGroupType : Prop :=
  ∃ (A : SetAlg.{s, w} groupSignatureValue.{s})
    (e : AlgIso (groupAlgebraValue.{0, s} (Multiplicative ℤ)) A.algebra),
    setGroupClassValue A ∧
      generatedSubuniverseValue A.algebra {e.toEquiv (Multiplicative.ofAdd (1 : ℤ))} = Set.univ ∧
      Infinite A.Carrier

def SetGroupClassNotLocallyFiniteType : Prop :=
  ¬ setIsLocallyFiniteValue setGroupClassValue.{s, w}

end UniversalAlgebra.LocalFinitenessSpec
