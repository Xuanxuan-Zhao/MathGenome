import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.AbsoluteTermFreeProperty
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeKernel
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.IdentityModelOperators
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe u

namespace UniversalAlgebra.HSPRepresentationSpec

open IdentityModelOperatorsSpec (idValue modValue)
open RelativeFreeKernelSpec (algebraValue generatorValue quotientMapValue)

/-- The identity assignment on the carrier gives a surjective quotient factor. -/
def ExistsSurjectiveEvaluationType : Prop :=
  ∀ {S : Signature.{u}} (K : Set (NonemptyAlg.{u, u} S))
    (A : NonemptyAlg.{u, u} S), A ∈ modValue (idValue K) →
      ∃ f : Hom (algebraValue K A.val.Carrier) A.val.algebra,
        HomomorphismSpec.compValue f (quotientMapValue K A.val.Carrier) =
          AbsoluteTermFreePropertySpec.evalHomValue A.val.algebra id ∧
        (∀ a : A.val.Carrier, f (generatorValue K a) = a) ∧
        Function.Surjective f

/-- Every model of the identities of the class lies in its HSP closure. -/
def ModIdSubsetHSPType : Prop :=
  ∀ {S : Signature.{u}} (K : Set (NonemptyAlg.{u, u} S)),
    modValue (idValue K) ⊆ VarietyOperatorSpec.hspValue K

end UniversalAlgebra.HSPRepresentationSpec

universe s w

namespace UniversalAlgebra.SetHSPRepresentationSpec

open SetIdentityModelOperatorsSpec (idValue modValue)
open SetRelativeFreeSpec (algebra generator quotientMap)

/-- Namesake evaluation factors surjectively through the original marked quotient. -/
def ExistsSurjectiveEvaluationType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (A : SetAlg.{s, w} S),
    modValue (idValue K) A →
      ∃ f : Hom (algebra K A.Carrier) A.algebra,
        HomomorphismSpec.compValue f (quotientMap K A.Carrier) =
          AbsoluteTermFreePropertySpec.evalHomValue A.algebra id ∧
        (∀ a : A.Carrier, f (generator K a) = a) ∧
        Function.Surjective f

/-- The reverse HSP inclusion for the full class on an internal signature. -/
def ModIdSubsetHSPType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    ∀ A, modValue (idValue K) A → SetVarietyOperatorSpec.hspValue K A

end UniversalAlgebra.SetHSPRepresentationSpec
