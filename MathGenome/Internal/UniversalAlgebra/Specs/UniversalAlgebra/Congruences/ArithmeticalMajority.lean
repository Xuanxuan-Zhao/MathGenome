import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s w

namespace UniversalAlgebra.ArithmeticalMajoritySpec

/-- An arithmetical variety has one ternary majority term valid in all of its members.
The signature's original symbol type is realizable as a set in the ambient ZFC model. -/
def HasMajorityTermOfArithmeticalType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    SetVarietyOperatorSpec.varietyValue K →
      SetTermConditionsSpec.arithmeticalValue K → SetTermConditionsSpec.hasMajorityValue K

end UniversalAlgebra.ArithmeticalMajoritySpec
