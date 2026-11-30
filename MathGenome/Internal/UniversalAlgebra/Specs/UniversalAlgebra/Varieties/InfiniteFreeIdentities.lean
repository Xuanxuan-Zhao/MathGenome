import Mathlib.Basic.Finite.Defs
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeKernel
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.IdentityModelOperators

universe s w x y

namespace UniversalAlgebra.InfiniteFreeIdentitiesSpec

/-- The free quotient on infinitely many generators has exactly the identities of the class. -/
def SatisfiesIdentityIffOfInfiniteType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S)
    {X : Type x} [Infinite X] {Y : Type y} (p q : Term S Y),
    IdentitySemanticsSpec.satisfiesIdentityValue (SetRelativeFreeSpec.algebra K X) p q ↔
      SetIdentityModelOperatorsSpec.classSatisfiesIdentityValue K p q

end UniversalAlgebra.InfiniteFreeIdentitiesSpec
