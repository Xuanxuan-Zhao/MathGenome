import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.VarietyTypes
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.LocalFiniteness

/-! Independent specification for the forward direction of TC12. -/

universe s w

namespace TopicsUA.Tame.TaylorExcludesUnaryTypeSpec

open UniversalAlgebra VarietyTypesSpec

def OmitsTypeOneOfHasTaylorTermType : Prop :=
  ∀ {S : Signature.{s}} (V : SetAlgClass.{s, w} S),
    V.IsVariety → V.IsLocallyFinite → hasTaylorTermValue V → omitsTypeOneValue V

end TopicsUA.Tame.TaylorExcludesUnaryTypeSpec
