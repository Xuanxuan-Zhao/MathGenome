import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Model

namespace ArithmeticShiftLaws.ResidueRepresentationSpec
universe u v

/-- An ergodic observed model law admits a residue-only sampling representation. -/
def representationStatement : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
    (law : ShiftLawSpec.ProcessLaw E),
    ModelSpec.isModelLaw.{u, v} law →
    ConditionalLawSpec.isErgodicValue law →
    ModelSpec.isResidueModelLaw law

end ArithmeticShiftLaws.ResidueRepresentationSpec
