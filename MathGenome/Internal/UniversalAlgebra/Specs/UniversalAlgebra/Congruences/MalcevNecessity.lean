import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s w

namespace UniversalAlgebra.MalcevNecessitySpec

/-- A congruence-permutable variety has a single ternary Mal'cev term
whose identities hold in every member of the variety. -/
def HasMalcevTermOfCongruencePermutable : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    SetVarietyOperatorSpec.varietyValue K →
    SetTermConditionsSpec.classPermutableValue K →
    SetTermConditionsSpec.hasMalcevValue K

end UniversalAlgebra.MalcevNecessitySpec
