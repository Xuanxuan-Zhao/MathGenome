import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeExtension
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe u

namespace UniversalAlgebra.CarrierPresentationSpec

open RelativeFreeExtensionSpec (extensionValue)
open RelativeFreeKernelSpec (generatorValue)
open QuotientAlgebraSpec (quotientAlgebraValue quotientMapValue)
open VarietyOperatorSpec

/-- The kernel of evaluation at the namesake assignment presents each algebra in the class. -/
def CarrierPresentationType : Prop :=
  ∀ {S : Signature.{u}} (K : classValue.{u, u} S),
    isoClosureValue K → subalgebraClosureValue K → productClosureValue K → imageClosureValue K →
    ∀ (A : NonemptyAlg.{u, u} S) (hA : K A),
      let h := extensionValue K A hA (id : A.val.Carrier → A.val.Carrier)
      let θ := KernelSpec.kernelValue h
      let q := quotientMapValue θ
      let Q : NonemptyAlg.{u, u} S :=
        ⟨⟨Quotient θ.toSetoid, quotientAlgebraValue θ⟩,
          (A.property.map (generatorValue K)).map q⟩
      K Q ∧ ∃ e : AlgIso Q.val.algebra A.val.algebra,
        (∀ t, e (q t) = h t) ∧ (∀ a, e (q (generatorValue K a)) = a)

end UniversalAlgebra.CarrierPresentationSpec

universe s w

namespace UniversalAlgebra.SetCarrierPresentationSpec

open SetRelativeFreeSpec (algebra generator)
open SetRelativeFreeExtensionSpec (extension)
open QuotientAlgebraSpec (quotientAlgebraValue quotientMapValue)
open SetVarietyOperatorSpec (varietyValue)

def CarrierPresentationType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s,w} S),
    varietyValue K → ∀ (A : SetAlg.{s,w} S) (hA : K A),
      let h := extension K A hA (id : A.Carrier → A.Carrier)
      let θ := KernelSpec.kernelValue h
      let q := quotientMapValue θ
      ∃ (Q : SetAlg.{s,w} S) (eQ : AlgIso (quotientAlgebraValue θ) Q.algebra),
        K Q ∧ ∃ e : AlgIso Q.algebra A.algebra,
          (∀ t, e (eQ (q t)) = h t) ∧ (∀ a, e (eQ (q (generator K a))) = a)

end UniversalAlgebra.SetCarrierPresentationSpec
