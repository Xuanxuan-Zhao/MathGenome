import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe s u

namespace UniversalAlgebra.OperatorReorderingSpec

open VarietyOperatorSpec

def HExtensive : Prop :=
  ∀ {sig : Signature.{s}} (K : classValue.{s, u} sig) ⦃A⦄, K A → imageValue K A

def SExtensive : Prop :=
  ∀ {sig : Signature.{s}} (K : classValue.{s, u} sig) ⦃A⦄, K A → subalgebraValue K A

def PExtensive : Prop :=
  ∀ {sig : Signature.{s}} (K : classValue.{s, u} sig) ⦃A⦄, K A → productValue K A

def HMonotone : Prop :=
  ∀ {sig : Signature.{s}} {K L : classValue.{s, u} sig},
    (∀ ⦃A⦄, K A → L A) → ∀ ⦃A⦄, imageValue K A → imageValue L A

def SMonotone : Prop :=
  ∀ {sig : Signature.{s}} {K L : classValue.{s, u} sig},
    (∀ ⦃A⦄, K A → L A) → ∀ ⦃A⦄, subalgebraValue K A → subalgebraValue L A

def PMonotone : Prop :=
  ∀ {sig : Signature.{s}} {K L : classValue.{s, u} sig},
    (∀ ⦃A⦄, K A → L A) → ∀ ⦃A⦄, productValue K A → productValue L A

def HIdempotent : Prop :=
  ∀ {sig : Signature.{s}} (K : classValue.{s, u} sig), imageValue (imageValue K) = imageValue K

def SIdempotent : Prop :=
  ∀ {sig : Signature.{s}} (K : classValue.{s, u} sig),
    subalgebraValue (subalgebraValue K) = subalgebraValue K

def PIdempotent : Prop :=
  ∀ {sig : Signature.{s}} (K : classValue.{s, u} sig),
    productValue (productValue K) = productValue K

def SHSubsetHS : Prop :=
  ∀ {sig : Signature.{s}} (K : classValue.{s, u} sig) ⦃A⦄,
    subalgebraValue (imageValue K) A → imageValue (subalgebraValue K) A

def PSSubsetSP : Prop :=
  ∀ {sig : Signature.{s}} (K : classValue.{s, u} sig) ⦃A⦄,
    productValue (subalgebraValue K) A → subalgebraValue (productValue K) A

def PHSubsetHP : Prop :=
  ∀ {sig : Signature.{s}} (K : classValue.{s, u} sig) ⦃A⦄,
    productValue (imageValue K) A → imageValue (productValue K) A

end UniversalAlgebra.OperatorReorderingSpec

namespace UniversalAlgebra.SetOperatorReorderingSpec

universe w

open SetVarietyOperatorSpec

def HExtensive : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig) ⦃A⦄, K A → imageValue K A

def SExtensive : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig) ⦃A⦄, K A → subalgebraValue K A

def PExtensive : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig) ⦃A⦄, K A → productValue K A

def HMonotone : Prop :=
  ∀ {sig : Signature.{s}} {K L : SetAlgClass.{s, w} sig}, K ≤ L → imageValue K ≤ imageValue L

def SMonotone : Prop :=
  ∀ {sig : Signature.{s}} {K L : SetAlgClass.{s, w} sig},
    K ≤ L → subalgebraValue K ≤ subalgebraValue L

def PMonotone : Prop :=
  ∀ {sig : Signature.{s}} {K L : SetAlgClass.{s, w} sig}, K ≤ L → productValue K ≤ productValue L

def HIdempotent : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig), imageValue (imageValue K) = imageValue K

def SIdempotent : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig),
    subalgebraValue (subalgebraValue K) = subalgebraValue K

def PIdempotent : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig),
    productValue (productValue K) = productValue K

def SHSubsetHS : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig),
    subalgebraValue (imageValue K) ≤ imageValue (subalgebraValue K)

def PSSubsetSP : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig),
    productValue (subalgebraValue K) ≤ subalgebraValue (productValue K)

def PHSubsetHP : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig),
    productValue (imageValue K) ≤ imageValue (productValue K)

end UniversalAlgebra.SetOperatorReorderingSpec
