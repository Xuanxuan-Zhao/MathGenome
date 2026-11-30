import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s w

namespace UniversalAlgebra.PixleyTheoremSpec

/-- A variety is arithmetical exactly when one ternary Pixley term works in all
its members. The signature's symbols are realizable as a set in the ambient model. -/
def IsArithmeticalIffHasPixleyTermType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S),
    SetVarietyOperatorSpec.varietyValue K →
      (SetTermConditionsSpec.arithmeticalValue K ↔ SetTermConditionsSpec.hasPixleyValue K)

/-- One common Pixley term exists exactly when there are common Mal'cev and
majority terms for the same class. -/
def HasPixleyTermIffHasMalcevAndMajorityTermsType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S),
    SetTermConditionsSpec.hasPixleyValue K ↔
      (SetTermConditionsSpec.hasMalcevValue K ∧ SetTermConditionsSpec.hasMajorityValue K)

end UniversalAlgebra.PixleyTheoremSpec
