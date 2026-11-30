import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.DayNecessity

universe s w

namespace UniversalAlgebra.DayTheoremSpec

/-- A variety over a signature in the ambient set model is congruence modular
if and only if a single Day sequence works in all its members. -/
def CongruenceModularIffHasDayTermsType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    SetVarietyOperatorSpec.varietyValue K →
      (SetTermConditionsSpec.classModularValue K ↔ SetTermConditionsSpec.hasDayValue K)

/-- The designated modular equality in the original four-generator free
quotient is equivalent to the existence of a common Day sequence. -/
def ModularLawIffHasDayTermsType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    SetVarietyOperatorSpec.varietyValue K →
      (DayNecessitySpec.modularLaw K ↔ SetTermConditionsSpec.hasDayValue K)

end UniversalAlgebra.DayTheoremSpec
