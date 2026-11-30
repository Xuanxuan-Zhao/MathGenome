import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s w

namespace UniversalAlgebra.MalcevTheoremSpec

/-- A variety is congruence permutable exactly when a single ternary term
satisfies both Mal'cev identities in every member. -/
def CongruencePermutableIffHasMalcevTermType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    SetVarietyOperatorSpec.varietyValue K →
      (SetTermConditionsSpec.classPermutableValue K ↔ SetTermConditionsSpec.hasMalcevValue K)

end UniversalAlgebra.MalcevTheoremSpec
