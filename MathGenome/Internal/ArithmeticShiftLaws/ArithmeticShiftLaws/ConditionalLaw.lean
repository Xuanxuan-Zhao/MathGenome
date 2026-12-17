import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConditionalLaw

namespace ArithmeticShiftLaws

/-- A stationary joining with zero-entropy background in which the
conditional block laws are products of the conditional site laws. -/
noncomputable abbrev IsConditionalProductJoining :=
  @ConditionalLawSpec.isConditionalProductJoiningValue

/-- Existence of a conditional product joining with the given observed law. -/
noncomputable abbrev HasConditionalProduct.{u, v} :=
  @ConditionalLawSpec.hasConditionalProductValue.{u, v}

/-- Ergodicity of the path shift. -/
abbrev IsErgodic := @ConditionalLawSpec.isErgodicValue

/-- Ergodicity of every positive power of the path shift. -/
abbrev IsTotallyErgodic := @ConditionalLawSpec.isTotallyErgodicValue

/-- Ergodicity of the shift on two independent copies of the path. -/
noncomputable abbrev IsWeaklyMixing := @ConditionalLawSpec.isWeaklyMixingValue

end ArithmeticShiftLaws
