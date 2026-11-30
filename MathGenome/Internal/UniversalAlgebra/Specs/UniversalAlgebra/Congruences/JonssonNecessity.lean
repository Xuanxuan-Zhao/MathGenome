import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeKernel

universe s w

namespace UniversalAlgebra.JonssonNecessitySpec

/-- Distributivity of the original three-generated relative free algebra
suffices for one Jónsson sequence valid throughout the variety. -/
def ExtractType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    SetVarietyOperatorSpec.varietyValue K →
    TermConditionsSpec.algebraDistributiveValue (SetRelativeFreeSpec.algebra K (Fin 3)) →
    SetTermConditionsSpec.hasJonssonValue K

end UniversalAlgebra.JonssonNecessitySpec
