import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s w

namespace UniversalAlgebra.JonssonTheoremSpec

/-- Congruence distributivity throughout a variety is equivalent to the
existence of a common sequence of Jónsson terms. -/
def EquivalenceType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (V : SetAlgClass.{s, w} S),
    SetVarietyOperatorSpec.varietyValue V →
    (SetTermConditionsSpec.classDistributiveValue V ↔ SetTermConditionsSpec.hasJonssonValue V)

end UniversalAlgebra.JonssonTheoremSpec
