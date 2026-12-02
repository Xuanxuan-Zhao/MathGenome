import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.VarietyTypes
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.LocalFiniteness

/-! The type-one witness in the converse direction of TC12. -/

universe s w

namespace TopicsUA.Tame.UnaryTypeWitnessSpec

open UniversalAlgebra

/-- A locally finite variety with no Taylor term contains a finite algebra
with a prime congruence interval of unary type. -/
def ExistsUnaryTypeWitness : Prop :=
  ∀ {S : Signature.{s}} (V : SetAlgClass.{s, w} S),
    V.IsVariety → V.IsLocallyFinite → ¬ VarietyTypesSpec.hasTaylorTermValue V →
    ∃ B : SetAlg.{s, w} S, V B ∧ Finite B.Carrier ∧
      ∃ α β : Congruence B.algebra, MinimalImagesSpec.isPrimeIntervalValue α β ∧
        PrimeTypesSpec.hasPrimeTypeValue α β (0 : Fin 5)

end TopicsUA.Tame.UnaryTypeWitnessSpec
