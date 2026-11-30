import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeExtension
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe u

namespace UniversalAlgebra.RelativeFreeInClassSpec

/-- The canonical term quotient is a free member of any class with the stated
closures. Product closure includes products indexed by the empty type. -/
def FreeMemberType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : VarietyOperatorSpec.classValue.{u, u} S)
    (hX : Nonempty (Term S X)),
    VarietyOperatorSpec.isoClosureValue K →
    VarietyOperatorSpec.subalgebraClosureValue K →
    VarietyOperatorSpec.productClosureValue K →
    K (RelativeFreeKernelSpec.bundledValue K X hX) ∧
      AbsoluteTermFreePropertySpec.isFreeOnValue K (RelativeFreeKernelSpec.algebraValue K X)
        (RelativeFreeKernelSpec.generatorValue K)

end UniversalAlgebra.RelativeFreeInClassSpec

universe s w x

namespace UniversalAlgebra.SetRelativeFreeInClassSpec

open SetRelativeFreeSpec (algebra generator bundled bundledIso)
open SetVarietyOperatorSpec (isoClosureValue subalgebraClosureValue productClosureValue)

def FreeMemberType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s,w} S)
    [Small.{w} (Term S X)] (hX : Nonempty (Term S X)),
    isoClosureValue K → subalgebraClosureValue K → productClosureValue K →
    K (bundled K X hX) ∧ SetAlgClass.freeOn K (algebra K X) (generator K) ∧
      SetAlgClass.freeOn K (bundled K X hX).algebra
        ((bundledIso K X hX).toEquiv ∘ generator K)

end UniversalAlgebra.SetRelativeFreeInClassSpec
