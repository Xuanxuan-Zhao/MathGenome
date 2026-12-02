import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.VarietyTypes
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.LocalFiniteness

/-! Independent specification of TC12. -/

universe s w

namespace TopicsUA.Tame.TypeOmissionSpec

open UniversalAlgebra VarietyTypesSpec

/-- A locally finite variety omits type 1 exactly when it has a Taylor term. -/
def OmitsTypeOneIffHasTaylorTermType : Prop :=
  ∀ {S : Signature.{s}} (V : SetAlgClass.{s, w} S),
    V.IsVariety → V.IsLocallyFinite → (omitsTypeOneValue V ↔ hasTaylorTermValue V)

end TopicsUA.Tame.TypeOmissionSpec
