import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.QuasiIdentitySemantics
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Ultraproduct

universe s w

namespace UniversalAlgebra.QuasivarietyTheoremSpec

open QuasiIdentitySemanticsSpec (satisfiesQuasiIdentityValue)
open SetQuasiIdentitySemanticsSpec (isQuasivarietyValue quasiIdentityModelsValue)

set_option linter.checkUnivs false in
def ValidQuasiIdentitiesType :=
  ∀ {S : Signature.{s}}, SetAlgClass.{s, w} S → Set (QuasiIdentity S)

/-- All quasi-identities satisfied in every original member of the class. -/
def validQuasiIdentitiesValue : ValidQuasiIdentitiesType.{s, w} :=
  fun K => {q | ∀ A, K A → satisfiesQuasiIdentityValue A.algebra q}

def ValidQuasiIdentitiesSmall : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    Small.{w} ↥(validQuasiIdentitiesValue K)

set_option linter.checkUnivs false in
def ClosurePropertiesType :=
  ∀ {S : Signature.{s}}, SetAlgClass.{s, w} S → Prop

/-- The last condition uses the actual elements of any set in the ZFC model.
The product closure includes the empty family. -/
def closurePropertiesValue : ClosurePropertiesType.{s, w} :=
  fun {S} K =>
    SetVarietyOperatorSpec.isoClosureValue K ∧
    SetVarietyOperatorSpec.subalgebraClosureValue K ∧
    SetVarietyOperatorSpec.productClosureValue K ∧
    (∀ (I : ZFSet.{w}) (B : ↥I → SetAlg.{s, w} S) (U : Ultrafilter ↥I)
      (A : SetAlg.{s, w} S), (∀ i, K (B i)) →
      AlgIso (UltraproductSpec.algebraValue (fun i => (B i).algebra) U) A.algebra → K A)

def ModelsOfValidQuasiIdentities : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    closurePropertiesValue K → quasiIdentityModelsValue (validQuasiIdentitiesValue K) = K

def QuasivarietyTheorem : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    isQuasivarietyValue K ↔ closurePropertiesValue K

end UniversalAlgebra.QuasivarietyTheoremSpec
