import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras

universe s u

namespace UniversalAlgebra.VarietyOperatorSpec

def ClassType := Signature.{s} → Type (max s (u + 1))

def classValue : ClassType.{s, u} :=
  fun sig => NonemptyAlg.{s, u} sig → Prop

def OperatorType :=
  {sig : Signature.{s}} → classValue.{s, u} sig → classValue.{s, u} sig

def isoValue : OperatorType.{s, u} := fun K A =>
  ∃ B, K B ∧ Nonempty (AlgIso B.val.algebra A.val.algebra)

def imageValue : OperatorType.{s, u} := fun K A =>
  ∃ B, K B ∧ ∃ f : Hom B.val.algebra A.val.algebra, Function.Surjective f

def subalgebraValue : OperatorType.{s, u} := fun K A =>
  ∃ B, K B ∧ Nonempty (HomomorphismSpec.embeddingValue A.val.algebra B.val.algebra)

/-- The index ranges over every small type, including the empty type. -/
def productValue : OperatorType.{s, u} := fun {sig} K A =>
  ∃ (J : Type u) (B : J → NonemptyAlg.{s, u} sig),
    (∀ j, K (B j)) ∧ Nonempty (AlgIso (ProductSpec.nonemptyProductValue B).val.algebra A.val.algebra)

def hspValue : OperatorType.{s, u} := fun K =>
  imageValue (subalgebraValue (productValue K))

def ClosureType :=
  {sig : Signature.{s}} → classValue.{s, u} sig → Prop

def isoClosureValue : ClosureType.{s, u} := fun K =>
  ∀ ⦃A⦄, isoValue K A → K A

def imageClosureValue : ClosureType.{s, u} := fun K =>
  ∀ ⦃A⦄, imageValue K A → K A

def subalgebraClosureValue : ClosureType.{s, u} := fun K =>
  ∀ ⦃A⦄, subalgebraValue K A → K A

def productClosureValue : ClosureType.{s, u} := fun K =>
  ∀ ⦃A⦄, productValue K A → K A

def varietyValue : ClosureType.{s, u} := fun K =>
  isoClosureValue K ∧ imageClosureValue K ∧ subalgebraClosureValue K ∧ productClosureValue K

end UniversalAlgebra.VarietyOperatorSpec

namespace UniversalAlgebra.SetVarietyOperatorSpec

universe w i

def OperatorType :=
  {sig : Signature.{s}} → SetAlgClass.{s, w} sig → SetAlgClass.{s, w} sig

def isoValue : OperatorType.{s, w} := fun K A =>
  ∃ B, K B ∧ Nonempty (AlgIso B.algebra A.algebra)

def imageValue : OperatorType.{s, w} := fun K A =>
  ∃ B, K B ∧ ∃ f : Hom B.algebra A.algebra, Function.Surjective f

def subalgebraValue : OperatorType.{s, w} := fun K A =>
  ∃ B, K B ∧ Nonempty (HomomorphismSpec.embeddingValue A.algebra B.algebra)

def productValue : OperatorType.{s, w} := fun {sig} K A =>
  ∃ (J : Type w) (B : J → SetAlg.{s, w} sig),
    (∀ j, K (B j)) ∧
      Nonempty (AlgIso (ProductSpec.algebraValue (fun j => (B j).algebra)) A.algebra)

def hspValue : OperatorType.{s, w} := fun K =>
  imageValue (subalgebraValue (productValue K))

def ClosureType := {sig : Signature.{s}} → SetAlgClass.{s, w} sig → Prop

def isoClosureValue : ClosureType.{s, w} := fun K => ∀ ⦃A⦄, isoValue K A → K A

def imageClosureValue : ClosureType.{s, w} := fun K => ∀ ⦃A⦄, imageValue K A → K A

def subalgebraClosureValue : ClosureType.{s, w} := fun K => ∀ ⦃A⦄, subalgebraValue K A → K A

def productClosureValue : ClosureType.{s, w} := fun K => ∀ ⦃A⦄, productValue K A → K A

def varietyValue : ClosureType.{s, w} := fun K =>
  isoClosureValue K ∧ imageClosureValue K ∧ subalgebraClosureValue K ∧ productClosureValue K

def ProductOnSetIndicesType : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig) (A : SetAlg.{s, w} sig),
    productValue K A ↔
      ∃ (J : ZFSet.{w}) (B : ↥J → SetAlg.{s, w} sig),
        (∀ j, K (B j)) ∧
          Nonempty (AlgIso (ProductSpec.algebraValue (fun j => (B j).algebra)) A.algebra)

def ProductOfSmallFamilyType : Prop :=
  ∀ {sig : Signature.{s}} {I : Type i} [Small.{w} I]
    {K : SetAlgClass.{s, w} sig} {A : SetAlg.{s, w} sig} (B : I → SetAlg.{s, w} sig),
    (∀ i, K (B i)) →
    AlgIso (ProductSpec.algebraValue (fun i => (B i).algebra)) A.algebra → productValue K A

end UniversalAlgebra.SetVarietyOperatorSpec
